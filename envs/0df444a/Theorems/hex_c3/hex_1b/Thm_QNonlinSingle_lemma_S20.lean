-- Prove2me | Theorems.hex_c3.hex_1b.Thm_QNonlinSingle_lemma_S20
-- name    : QNonlinSingle.lemma_S20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.457767+00:00
-- url     : https://prove2.me/theorems/c31b176b-1fb1-57f6-82fa-017a9d024c50
-- title:
--   Lemma S20 — the inversion of (17) propagates errors linearly (corrected: coefficients of (17))
-- statement:
--   For every integer $t\ge2$ and every constant $c>0$ there is $C_{t,c}>0$ such that for every state $\rho_{AB}$, $0<\eta<1$ and reals $\hat\zeta^{PT}_2,\dots,\hat\zeta^{PT}_t$ with $|\hat\zeta^{PT}_k-\zeta^{PT}_k|\le c\eta$, the PT moments $\hat p^{PT}_k$ of Step 11 of Algorithm 2 (sequential inversion of the cycle-type expansion of $\zeta^{PT}_k$ in $p^{PT}_2,\dots,p^{PT}_k$, Eq. (17)) satisfy $|\hat p^{PT}_k-p^{PT}_k|\le C_{t,c}\,\eta$ for $k=2,\dots,t$.
--
--   Differences from the source:
--
--   - encoding: qubit subsystems A, B with d_A ≥ d_B, A = A₁A₂, d_A = d_{A₁}d_{A₂}, d_{A₂} = d_B → n_{A₁}, n_B : ℕ with d_{A₁} = 2^{n_{A₁}}, d_B = 2^{n_B}, d_A = d_{A₁}d_B; basis Fin d_A × Fin d_B, an A index split into (A₁, A₂) parts by finProdFinEquiv; reason: every qubit bipartition with n_A ≥ n_B is n_{A₁} = n_A − n_B; same instances
--   - reading: '≤ cη' with an unspecified c, conclusion O(η) → ∀ c > 0 ∃ C depending on t and c; reason: c is a fixed constant of the proof of Theorem 4
--   - correction: Eq. (17): ζ^PT_3 = 1/6 + p^PT_2/3 + p^PT_3/2, Step 11 solves (17) → the inversion map (invZeta) of the cycle-type expansion ζ^PT_3 = 1/6 + p^PT_2/2 + p^PT_3/3, and in general ζ^PT_k = (1/k!) Σ_π Π_cycles p^PT_{|c|}; reason: (S113) gives ζ^PT_k = (1/k!) Σ_π tr[(ρ^{⊤_B})^{⊗k} R_π]: the 3 transpositions of S_3 contribute p^PT_2 and the 2 three-cycles p^PT_3, so the printed coefficients 1/3, 1/2 are swapped (cf. ζ_3 in (3)); with the printed ones Step 11 would be biased
-- source:
--   arXiv:2605.09958v2, Lemma S20, SM p. 26 (PDF 36)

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

/-- arXiv:2605.09958v2, Lemma S20, SM p. 26 (PDF 36): for `t ≥ 2` and any fixed `c > 0`, if
`|ζ̂^{PT}_k − ζ^{PT}_k| ≤ cη` (`k = 2, …, t`, `0 < η < 1`), the PT moments `p̂^{PT}_k` obtained
by sequentially inverting the cycle-type expansion (17) (Step 11 of Algorithm 2) satisfy
`|p̂^{PT}_k − p^{PT}_k| = O(η)`, the constant depending only on `t` and `c`. -/
theorem lemma_S20 (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (nA1 nB : ℕ) (ρ : OpAB nA1 nB) (η : ℝ) (ζh : ℕ → ℝ),
      IsDensity ρ → 0 < η → η < 1 →
      (∀ k ∈ Finset.Icc 2 t, |ζh k - zetaPT ρ k| ≤ c * η) →
      ∀ k ∈ Finset.Icc 2 t, |invZeta ζh k - ptMoment ρ k| ≤ C * η := by sorry

end QNonlinSingle
