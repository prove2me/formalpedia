-- Prove2me | Theorems.hex_5d.hex_a0.Thm_QNonlinSingle_lemma_S19
-- name    : QNonlinSingle.lemma_S19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.611813+00:00
-- url     : https://prove2.me/theorems/5da0072c-f171-5bb8-ae3e-b2e44db7a23b
-- title:
--   Lemma S19 — pair-correlation bounds for the signed collision indicators
-- statement:
--   For every integer $k>1$ there is $C_k>0$ such that for all subsystems as in Algorithm 2, every state $\rho_{AB}$, unitary $2k$-design on $\mathcal H_A$, and index sets $S=\{i_1<\cdots<i_k\}$, $T=\{j_1<\cdots<j_k\}\subseteq\{1..N_M\}$, the function $f_2=\mathbb E[(\hat r_{i_1}\cdots\hat r_{i_k}\hat r_{j_1}\cdots\hat r_{j_k})\mathbb 1\{\hat b_{i_1}=\cdots=\hat b_{i_k}\}\mathbb 1\{\hat b_{j_1}=\cdots=\hat b_{j_k}\}]$ of (S116) satisfies $|f_2|\le C_kd_{A_1}d_B^{k-l}/d_A^{k+l}$ when $|S\cap T|=k-l$ with $l\in\{0,\dots,k-1\}$, and $|f_2-(d_{A_1}^2/d_A^{2k})(k!\,\zeta^{PT}_k)^2|\le C_kd_{A_1}/d_A^{2k}$ when $S\cap T=\emptyset$.
--
--   Differences from the source:
--
--   - encoding: qubit subsystems A, B with d_A ≥ d_B, A = A₁A₂, d_A = d_{A₁}d_{A₂}, d_{A₂} = d_B → n_{A₁}, n_B : ℕ with d_{A₁} = 2^{n_{A₁}}, d_B = 2^{n_B}, d_A = d_{A₁}d_B; basis Fin d_A × Fin d_B, an A index split into (A₁, A₂) parts by finProdFinEquiv; reason: every qubit bipartition with n_A ≥ n_B is n_{A₁} = n_A − n_B; same instances
--   - encoding: r̂ ∈ {+1, −1} → r̂ : Bool with sgn true = 1, sgn false = −1; reason: relabelling
--   - encoding: ℰ forms a unitary 2k-design: Φ_ℰ = Φ_H for the 2k-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2k) (published: equal moment operators E[U^{⊗2k} ⊗ Ū^{⊗2k}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U on H_A; per shot b̂ ∈ [d_{A₁}] (computational basis of A₁) and r̂ = ±1 from G_± = (I ± S)/2 on A₂ ∪ B; Born probabilities (S108) → ptmeSetting / ptmeLaw: the setting and data laws with outcome probabilities tr[ρ_U(|b⟩⟨b|_{A₁} ⊗ G_r)]; reason: the law of Algorithm 2's data
--   - reading: f₂ (S120), and the remainder in (S121) = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
-- source:
--   arXiv:2605.09958v2, Lemma S19, SM p. 22 (PDF 32)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S19, SM p. 22 (PDF 32): for a constant integer `k > 1`, a unitary
`2k`-design on `H_A` and index sets `S = {i₁ < ⋯ < i_k}`, `T = {j₁ < ⋯ < j_k}` of shots, the
function `f₂ = E[(r̂_{i₁}⋯r̂_{i_k} r̂_{j₁}⋯r̂_{j_k}) 1{b̂_{i₁} = ⋯ = b̂_{i_k}} 1{b̂_{j₁} = ⋯ = b̂_{j_k}}]`
of (S116) satisfies `f₂ = O(d_{A₁} d_B^{k−l}/d_A^{k+l})` when the tuples share `k − l` indices
(`l = 0, …, k − 1`), and `f₂ = O(d_{A₁}/d_A^{2k}) + (d_{A₁}²/d_A^{2k})(k! ζ^{PT}_k)²` when they
are disjoint; the constant depends only on `k`. -/
theorem lemma_S19 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (nA1 nB NM : ℕ) (ρ : OpAB nA1 nB) (μH ν : Measure (U (dimA nA1 nB)))
      (S T : Finset (Fin NM)),
      S.card = k → T.card = k → IsDensity ρ → IsHaarProb μH → IsExactDesign μH ν (2 * k) →
      let f₂ : ℝ := expect (ptmeSetting ν ρ NM) (fun x =>
        (∏ i ∈ S, sgn (x.2 i).2) * (∏ j ∈ T, sgn (x.2 j).2) *
          (if AllEqualOn (fun i => (x.2 i).1) S then 1 else 0) *
          (if AllEqualOn (fun i => (x.2 i).1) T then 1 else 0))
      (∀ l ∈ Finset.range k, (S ∩ T).card = k - l →
        |f₂| ≤ C * (2 ^ nA1 : ℝ) * (2 ^ nB : ℝ) ^ (k - l) / (dimA nA1 nB : ℝ) ^ (k + l)) ∧
      ((S ∩ T).card = 0 →
        |f₂ - (2 ^ nA1 : ℝ) ^ 2 / (dimA nA1 nB : ℝ) ^ (2 * k) * ((k.factorial : ℝ) * zetaPT ρ k) ^ 2| ≤
          C * (2 ^ nA1 : ℝ) / (dimA nA1 nB : ℝ) ^ (2 * k)) := by sorry

end QNonlinSingle
