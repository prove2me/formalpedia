-- Prove2me | Theorems.hex_86.hex_35.Thm_BeyondKappaQLS_theorem_3
-- name    : BeyondKappaQLS.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:55.463522+00:00
-- url     : https://prove2.me/theorems/863536f0-100f-589d-bee7-c76e166ec379
-- title:
--   Theorem 3 (beyond-$\kappa$ solver from the weak truncation property with optimal state preparation) (corrected: success-probability margin)
-- statement:
--   Let $U(O_A,O_b,\kappa,\alpha_x,\varepsilon)$ be a query algorithm with:
--   - the weak truncation property (Definition 3);
--   - an optimal query complexity of initial state preparation ($O(\alpha_{\kappa_{\mathrm{eff}}}/\|x\|)$ queries to $O_b$);
--   - a success-probability margin: for every $\mu\ge1$ there is $c>0$ such that its success probability is at least $1/2+c$ whenever the truncated guarantee (81) applies.
--
--   Then for every $\mu\ge1$ there are constants $C>0$ and $\varepsilon_0>0$ such that the following holds for every instance ($A$ invertible with $\|A\|\le1$ block encoded by $O_A$, $|b\rangle$ a normalized state prepared by $O_b$, $x=A^{-1}|b\rangle$, $|x\rangle=x/\|x\|$). For every $\alpha_x$ with $1/\mu\le\alpha_x/\|x\|\le\mu$, every $0<\varepsilon<\min(1,\varepsilon_0)$ and every $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}(\varepsilon)$, $U(O_A,O_b,\alpha_{\kappa_{\mathrm{eff}}},\alpha_x,\varepsilon)$ succeeds with probability $>1/2$, and its normalized output is within $C\varepsilon$ of $|x\rangle$ (83).
--
--   Differences from the source:
--   - correction: the solver's success probability > 1/2 in (81) suffices for success probability > 1/2 of U(O_A, O_b, …) (step (87), p. 28) → added premise HasSuccessMargin: success probability ≥ 1/2 + c (c > 0 depending only on µ) whenever (81) applies; reason: (87) infers success > 1/2 for U(O_b) from success > 1/2 for U(O_beff) and the O(ε) perturbation (84); without a margin, a success probability arbitrarily close to 1/2 can drop below 1/2. Excluded: solvers whose truncated-regime success probability is not bounded away from 1/2. With the margin, (84) and ‖O_beff − O_b‖ ≤ √2 ε‖x‖/α (Corollary 6) give success > 1/2 for ε < ε₀. The paper itself reads success probability > 1/2 as a constant probability: after (66), p. 22, the solver is "guaranteed to succeed with a constant probability"
--   - reading: ε > 0 sufficiently small → ∃ ε₀ > 0 depending only on µ and the solver's constants, uniform over instances; reason: if ε₀ could depend on the instance, then for small ε one has |b_eff⟩ = |b⟩ and the theorem would reduce to Definition 3; the proof's threshold comes from (84), which depends only on the constants
--   - reading: α_x a constant multiplicative approximation of ‖x‖ (1/µ ≤ α_x/‖x‖ ≤ µ, µ = O(1)) → for every µ ≥ 1 (constants may depend on µ) and every α_x with 1/µ ≤ α_x/‖x‖ ≤ µ; reason: Eq. (32) and p. 14: µ is a constant and O(·) constants may depend on it
--   - reading: O(ε) (Eq. (30): within a fixed constant factor of ε) → ≤ C·ε with an explicit constant C > 0 quantified before the instance and ε; reason: the Section 2.3 convention (p. 14)
--   - encoding: with success probability > 1/2, ‖normalized (⟨0|⊗I)U|00⟩ − target‖ = O(ε) → Succeeds: ‖(⟨0|⊗I)U|00⟩‖² > 1/2 and ‖normalize((⟨0|⊗I)U|00⟩) − target‖ ≤ Cε; reason: Eq. (30) (p. 14) states both conditions together
--   - reading: a solver U(O_A, O_b, …) making queries to O_A, O_b (Eq. (33)) → a query algorithm: oracle-independent unitary gates interleaved with (controlled) calls of O_A, O_A†, O_b, O_b†, chosen per (N, n_A, parameters); queries = number of calls; reason: Section 2.3 (p. 15) measures complexity by the number of oracle calls, which requires a query structure
--   - reading: A block encoded by O_A (Eq. (20), A = G_1† O_A G_0) → standard form A = (⟨0|⊗I) O_A (|0⟩⊗I), O_A unitary on ℂ^{nA} ⊗ ℂ^N for every ancilla size nA ≥ 1; reason: the paper's first simplified form (p. 12), used by its solvers (Eq. (100)); any block encoding with query-free isometries G_0, G_1 becomes one of this form at the same query cost
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Theorem 3, p. 27

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Theorem 3** (beyond-κ solver based on effective state truncation, arXiv:2607.07691v2, p. 27;
corrected: success-probability margin). Let `U` be a query algorithm with the weak truncation
property (Definition 3) and an optimal query complexity of initial state preparation, whose
success probability in the truncated regime (81) is at least `1/2 + c` for a constant `c > 0`
(depending only on `μ`). Then for every `μ ≥ 1` there are constants `C > 0` and `ε₀ > 0` such
that for every instance (`A` invertible with `‖A‖ ≤ 1` block encoded by `O_A`, `|b⟩` a normalized
state prepared by `O_b`, `x = A⁻¹|b⟩`), every `μ`-approximation `α_x` of `‖x‖`, every
`0 < ε < min(1, ε₀)` and every `α_κeff ≥ κ_eff(ε)`, `U(O_A, O_b, α_κeff, α_x, ε)` succeeds with
probability `> 1/2` and its normalized output is within `Cε` of `|x⟩` (83). -/
theorem theorem_3 (U : QueryAlg (ℝ × ℝ × ℝ)) (hW : HasWeakTruncation U)
    (hQ : HasOptimalStatePrep U) (hM : HasSuccessMargin U) :
    ∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
        (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
        IsQLSInstance A b OA Ob → ∀ αx : ℝ, IsNormApprox μ αx (solution A b) →
        ∀ α ε : ℝ, 0 < ε → ε < 1 → ε < ε₀ → effCond A b ε ≤ α →
          Succeeds (U.output N nA (α, αx, ε) OA Ob) (normalize (solution A b)) (C * ε) := by sorry

end BeyondKappaQLS
