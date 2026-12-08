-- Prove2me | Theorems.hex_d5.hex_a4.Thm_QNonlinSingle_lemma_S18
-- name    : QNonlinSingle.lemma_S18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.59209+00:00
-- url     : https://prove2.me/theorems/d5a43e0d-b35b-55dd-836e-738953553e59
-- title:
--   Lemma S18 — Var[Λ̂^U_k] = O(max{1/d_{A₁}, d^k/(d_{A₁}N_M^k)})
-- statement:
--   For every integer $k>1$ there is $C_k>0$ such that for all subsystems as in Algorithm 2, every state $\rho_{AB}$, every $N_M$ and every unitary $2k$-design on $\mathcal H_A$, $\operatorname{Var}[\hat\Lambda^U_k]\le C_k\max\{1/d_{A_1},\ d^k/(d_{A_1}N_M^k)\}$ with $d=d_Ad_B$.
--
--   Differences from the source:
--
--   - encoding: qubit subsystems A, B with d_A ≥ d_B, A = A₁A₂, d_A = d_{A₁}d_{A₂}, d_{A₂} = d_B → n_{A₁}, n_B : ℕ with d_{A₁} = 2^{n_{A₁}}, d_B = 2^{n_B}, d_A = d_{A₁}d_B; basis Fin d_A × Fin d_B, an A index split into (A₁, A₂) parts by finProdFinEquiv; reason: every qubit bipartition with n_A ≥ n_B is n_{A₁} = n_A − n_B; same instances
--   - encoding: r̂ ∈ {+1, −1} → r̂ : Bool with sgn true = 1, sgn false = −1; reason: relabelling
--   - encoding: ℰ forms a unitary 2k-design: Φ_ℰ = Φ_H for the 2k-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2k) (published: equal moment operators E[U^{⊗2k} ⊗ Ū^{⊗2k}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U on H_A; per shot b̂ ∈ [d_{A₁}] (computational basis of A₁) and r̂ = ±1 from G_± = (I ± S)/2 on A₂ ∪ B; Born probabilities (S108) → ptmeSetting / ptmeLaw: the setting and data laws with outcome probabilities tr[ρ_U(|b⟩⟨b|_{A₁} ⊗ G_r)]; reason: the law of Algorithm 2's data
--   - reading: Var[Λ̂^U_k] = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
-- source:
--   arXiv:2605.09958v2, Lemma S18, SM p. 21 (PDF 31)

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

/-- arXiv:2605.09958v2, Lemma S18, SM p. 21 (PDF 31): for a constant integer `k > 1` and a unitary
`2k`-design on `H_A`, `Var[Λ̂^U_k] = O(max{1/d_{A₁}, d^k/(d_{A₁} N_M^k)})`, `d = d_A d_B`. -/
theorem lemma_S18 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (nA1 nB NM : ℕ) (ρ : OpAB nA1 nB) (μH ν : Measure (U (dimA nA1 nB))),
      IsDensity ρ → IsHaarProb μH → IsExactDesign μH ν (2 * k) →
      var (ptmeSetting ν ρ NM) (fun x => Lamhat (nB := nB) k x.2) ≤
        C * max (1 / (2 ^ nA1 : ℝ)) (((dimA nA1 nB : ℝ) * (2 ^ nB : ℝ)) ^ k / ((2 ^ nA1 : ℝ) * (NM : ℝ) ^ k)) := by sorry

end QNonlinSingle
