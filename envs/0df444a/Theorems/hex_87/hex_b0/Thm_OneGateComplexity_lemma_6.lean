-- Prove2me | Theorems.hex_87.hex_b0.Thm_OneGateComplexity_lemma_6
-- name    : OneGateComplexity.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:07.501989+00:00
-- url     : https://prove2.me/theorems/87b07856-1903-5671-b403-3fc48df01ccb
-- title:
--   Lemma 6 — first selector: $\mathbb P[N_b<T_{\mathrm{act}}/2]\le(T_{\mathrm{act}}/(2D))^{R/2}$
-- statement:
--   Block model with $C_{\mathrm{mix}}$ satisfying (4.10), $R\ge1$ blocks, a choice of $P_e$ and the two-test selector with $\lambda=\alpha n$. There is an absolute $\alpha_0>0$ such that for $0<\alpha\le\alpha_0$ the number $N_b=\sum_jb_j$ of gates passing the first test satisfies
--   $$\mathbb P\Big[N_b<\frac{T_{\mathrm{act}}}2\Big]\le\Big(\frac{T_{\mathrm{act}}}{2D}\Big)^{R/2},\qquad T_{\mathrm{act}}=dR.\qquad(4.17)$$
--
--   Differences from the source:
--   - reading: λ = αn with α > 0 sufficiently small (absolute) → ∃ α₀ > 0 ∀ α ∈ (0, α₀]; reason: standard reading of 'sufficiently small'; α₀ is uniform in n, R, r and the choice of P_e
--   - generalization: C_mix the constant of Lemma 4 → every C_mix ∈ ℕ satisfying (4.10) (hypothesis MixingBound C_mix); reason: the proof uses Lemma 4 only through (4.10); Lemma 4's constant is one such C_mix, so the source statement is a special case
--   - reading: R = T/(m + d), first assumed to be an integer ≥ 1 (p. 10) → R : ℕ with 1 ≤ R and T = (m + d)R gates; reason: Section 4's standing assumption for Lemmas 5–7
--   - encoding: a fixed weight-two Pauli P_e on each pair e (e.g. Z⊗Z) → an arbitrary choice pe : PairPauliChoice n, universally quantified; reason: the paper fixes any such choice; the statement holds for each
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 6, p. 16

import Mathlib
import Definitions.hex_5a.hex_c6.Def_OneGateComplexity_Selector

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 6 (arXiv:2609.17457v1, p. 16). Block model with `C_mix` satisfying (4.10) and the
two-test selector with `λ = αn`, `α > 0` sufficiently small: the number `N_b = Σ_j b_j` of gates
passing the first test satisfies `P[N_b < T_act/2] ≤ (T_act/(2D))^{R/2}` (4.17), `T_act = dR`. -/
theorem lemma_6 :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ Cmix : ℕ, MixingBound Cmix → ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ (n R : ℕ) (pe : PairPauliChoice n), 1 ≤ R →
        (circuitLaw n (blockT Cmix n R)).real
            {ω | (Nb Cmix R α pe ω : ℝ) < (Tact n R : ℝ) / 2} ≤
          ((Tact n R : ℝ) / (2 * (Ddim n : ℝ))) ^ ((R : ℝ) / 2) := by sorry

end OneGateComplexity
