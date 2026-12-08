-- Prove2me | Theorems.hex_71.hex_c0.Thm_QNonlinSingle_lemma_S17
-- name    : QNonlinSingle.lemma_S17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.344755+00:00
-- url     : https://prove2.me/theorems/71c0c793-e6f8-5029-9c8c-1c7abd6dc807
-- title:
--   Lemma S17 — E[Λ̂^U_k] = ζ^PT_k + O(1/d_A) under a unitary k-design on H_A
-- statement:
--   For every integer $k>1$ there is $C_k>0$ such that for all qubit subsystems $A=A_1A_2$, $B$ with $d_{A_2}=d_B$, every state $\rho$ on $\mathcal H_A\otimes\mathcal H_B$, every $N_M\ge k$ and every unitary $k$-design on $\mathcal H_A$, $|\mathbb E[\hat\Lambda^U_k]-\zeta^{PT}_k|\le C_k/d_A$.
--
--   Differences from the source:
--
--   - encoding: qubit subsystems A, B with d_A ≥ d_B, A = A₁A₂, d_A = d_{A₁}d_{A₂}, d_{A₂} = d_B → n_{A₁}, n_B : ℕ with d_{A₁} = 2^{n_{A₁}}, d_B = 2^{n_B}, d_A = d_{A₁}d_B; basis Fin d_A × Fin d_B, an A index split into (A₁, A₂) parts by finProdFinEquiv; reason: every qubit bipartition with n_A ≥ n_B is n_{A₁} = n_A − n_B; same instances
--   - encoding: r̂ ∈ {+1, −1} → r̂ : Bool with sgn true = 1, sgn false = −1; reason: relabelling
--   - encoding: ℰ forms a unitary k-design: Φ_ℰ = Φ_H for the k-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (k) (published: equal moment operators E[U^{⊗k} ⊗ Ū^{⊗k}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U on H_A; per shot b̂ ∈ [d_{A₁}] (computational basis of A₁) and r̂ = ±1 from G_± = (I ± S)/2 on A₂ ∪ B; Born probabilities (S108) → ptmeSetting / ptmeLaw: the setting and data laws with outcome probabilities tr[ρ_U(|b⟩⟨b|_{A₁} ⊗ G_r)]; reason: the law of Algorithm 2's data
--   - reading: the bias = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
--   - encoding: the estimator sums over i₁ < ⋯ < i_k ≤ N_M (implicitly N_M ≥ k) → hypothesis k ≤ N_M; reason: for N_M < k the normalization binom(N_M,k) vanishes and the estimator is undefined; Lean's x/0 = 0 would make the identity false
-- source:
--   arXiv:2605.09958v2, Lemma S17, SM p. 20 (PDF 30)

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

/-- arXiv:2605.09958v2, Lemma S17, SM p. 20 (PDF 30): for a constant integer `k > 1` and a unitary
`k`-design on `H_A`, `E[Λ̂^U_k] = ζ^{PT}_k + O(d_A^{-1})`, the constant depending only on `k`. -/
theorem lemma_S17 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (nA1 nB NM : ℕ) (ρ : OpAB nA1 nB) (μH ν : Measure (U (dimA nA1 nB))),
      k ≤ NM → IsDensity ρ → IsHaarProb μH → IsExactDesign μH ν k →
      |expect (ptmeSetting ν ρ NM) (fun x => Lamhat (nB := nB) k x.2) - zetaPT ρ k| ≤
        C / (dimA nA1 nB : ℝ) := by sorry

end QNonlinSingle
