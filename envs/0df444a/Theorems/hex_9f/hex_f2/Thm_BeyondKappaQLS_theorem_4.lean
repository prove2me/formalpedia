-- Prove2me | Theorems.hex_9f.hex_f2.Thm_BeyondKappaQLS_theorem_4
-- name    : BeyondKappaQLS.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:04.148127+00:00
-- url     : https://prove2.me/theorems/9ff2a281-ca1c-5c7f-8d31-1dfc182a9e5a
-- title:
--   Theorem 4 (filtering-based beyond-$\kappa$ solver: $O(\alpha/\varepsilon)$ queries, leading constant $3$, and norm estimation)
-- statement:
--   Let $A$ be invertible with $\|A\|\le1$, block encoded by $O_A$, $|b\rangle$ a normalized state prepared by $O_b$, $x=A^{-1}|b\rangle$, $|x\rangle=x/\|x\|$. Write $\alpha$ for a norm upper bound $\alpha_{A^{-1\dagger}|x\rangle}\ge\|A^{-1\dagger}|x\rangle\|$. There are an absolute constant $c>0$ and a query algorithm $U$ with parameters $(\alpha,\alpha_x,\varepsilon,\mu)$ such that:
--   - (151) for every constant $\mu\ge1$ there is $C>0$ such that, for every instance, every $\alpha\ge\|A^{-1\dagger}|x\rangle\|$, every $\alpha_x$ with $1/\mu\le\alpha_x/\|x\|\le\mu$ and every $0<\varepsilon<1$, $U$ prepares $|x\rangle$ to accuracy $\varepsilon$ with success probability $>1/2$. That is, $\|(\langle0|\otimes I)U|00\rangle\|^2>1/2$ and its normalization is within $c\varepsilon$ of $|x\rangle$. It uses at most $C\alpha/\varepsilon$ queries to $O_A$ and at most $C\alpha/\varepsilon$ queries to $O_b$.
--   - (152) In the limit $\mu\to1$, $\varepsilon\to0$, $\alpha_x\to\infty$, $\alpha\to\infty$, the solver has leading-order query complexity $3\alpha/\varepsilon$. For every $\delta>0$ there are $\mu_0>1$, $\varepsilon_0>0$, $X_0$, $A_0$ such that for $1\le\mu<\mu_0$, $0<\varepsilon<\varepsilon_0$, $\alpha_x\ge X_0$, $\alpha\ge A_0$ and all dimensions, both query counts $Q$ satisfy $|Q\varepsilon/\alpha-3|\le\delta$.
--   - (153) Otherwise, the solution norm can be estimated to a constant multiplicative accuracy. There are a query algorithm with parameter $\alpha$, followed by a computational-basis measurement and a classical estimate $e$, and constants $C>0$, $\alpha_0$, with:
--     - for every instance and every $\alpha\ge\|A^{-1\dagger}|x\rangle\|$, $1/4\le\|x\|/e<4$ with probability $\ge2/3$;
--     - for every $\alpha\ge\alpha_0$, at most $C\alpha\log\alpha\log\log\alpha$ queries to each of $O_A$ and $O_b$.
--
--   Differences from the source:
--   - reading: |x⟩ can be prepared … with query complexity O(α/ε) (151) → ∃ a query algorithm U (oracle-independent unitary gates, controlled calls of O_A, O_A†, O_b, O_b†) and, for every µ ≥ 1, C > 0 bounding both query counts by Cα/ε; reason: an existence claim about a query algorithm; the constant of a constant µ may depend on µ (p. 14)
--   - reading: prepared to accuracy ε → normalized output within c·ε of |x⟩ for an absolute constant c > 0 quantified first; reason: the Section 2.3 convention (Eq. (30), p. 14): accuracy up to a fixed constant factor
--   - reading: the solver uses α_{A^{-1†}|x⟩}, α_x and ε → the algorithm's parameters are (α, α_x, ε, µ); reason: the repetition count (127) uses µ; µ is a known constant
--   - reading: in the limit µ → 1, ε → 0, α_x → ∞, α → ∞ the solver has leading-order query complexity 3α/ε (152) → for the same algorithm, Q_A·ε/α → 3 and Q_b·ε/α → 3 along the product filter µ → 1⁺, ε → 0⁺, α_x → ∞, α → ∞, uniformly in N and n_A; reason: leading order means the ratio to 3α/ε tends to 1; (128) is a closed form in the parameters
--   - reading: the solution norm ‖x‖ can be estimated to a constant multiplicative accuracy (153) → a measured estimate e with 1/4 ≤ ‖x‖/e < 4 with probability ≥ 2/3; reason: the accuracy (147) and the union-bound probability 2/3 of Section 4.5 (p. 38)
--   - reading: query complexity O(α log α log log α) (153) → ∃ C, α₀: at most C·α log α log log α queries to each oracle for every α ≥ α₀; reason: O(·) as α → ∞; at α ≤ e the printed expression is ≤ 0 although queries are needed
--   - reading: query complexity Cost(O_A), Cost(O_b) terms → numbers of calls of O_A or O_A† and of O_b or O_b†; reason: Eq. (33): complexity counts oracle calls
--   - reading: A block encoded by O_A (Eq. (20), A = G_1† O_A G_0) → standard form A = (⟨0|⊗I) O_A (|0⟩⊗I), O_A unitary on ℂ^{nA} ⊗ ℂ^N for every ancilla size nA ≥ 1; reason: the paper's first simplified form (p. 12), used by its solvers (Eq. (100)); any block encoding with query-free isometries G_0, G_1 becomes one of this form at the same query cost
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Theorem 4, p. 38

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Theorem 4** (beyond-κ solver based on filtering with effective gap, arXiv:2607.07691v2,
pp. 38-39). There is an absolute constant `c > 0` and a query algorithm `U` with parameters
`(α, α_x, ε, μ)` (`α` the paper's `α_{A^{-1†}|x⟩}`) such that:
* (151) for every constant `μ ≥ 1` there is `C > 0` such that for every instance (`A` invertible
  with `‖A‖ ≤ 1` block encoded by `O_A`, `|b⟩` a normalized state prepared by `O_b`,
  `x = A⁻¹|b⟩`), every norm upper bound `α ≥ ‖A^{-1†}|x⟩‖`, every `α_x` with
  `1/μ ≤ α_x/‖x‖ ≤ μ` and every `0 < ε < 1`, the algorithm prepares `|x⟩` to accuracy `ε` (within
  `cε`) with success probability `> 1/2`, using at most `Cα/ε` queries to each of `O_A` and `O_b`;
* (152) its query counts are `3α/ε` to leading order in the limit `μ → 1`, `ε → 0`, `α_x → ∞`,
  `α → ∞`: `(count) · ε/α → 3` for both oracles, uniformly in the dimensions;
* (153) otherwise, the solution norm can be estimated to a constant multiplicative accuracy: there
  is a query algorithm with parameter `α` followed by a computational-basis measurement and a
  classical estimate `e` such that, with probability `≥ 2/3`, `1/4 ≤ ‖x‖/e < 4`, using at most
  `Cα log α log log α` queries to each of `O_A` and `O_b` for all `α ≥ α₀`. -/
theorem theorem_4 :
    ∃ c : ℝ, 0 < c ∧
    (∃ U : QueryAlg (ℝ × ℝ × ℝ × ℝ),
      -- (151)
      (∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ, 0 < C ∧
        ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ αx α ε : ℝ, IsNormApprox μ αx (solution A b) →
          vnorm ((A⁻¹)ᴴ *ᵥ normalize (solution A b)) ≤ α → 0 < ε → ε < 1 →
            Succeeds (U.output N nA (α, αx, ε, μ) OA Ob) (normalize (solution A b)) (c * ε) ∧
            (U.queriesA N nA (α, αx, ε, μ) : ℝ) ≤ C * α / ε ∧
            (U.queriesB N nA (α, αx, ε, μ) : ℝ) ≤ C * α / ε) ∧
      -- (152)
      (∀ δ : ℝ, 0 < δ → ∃ μ₀ : ℝ, 1 < μ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ X₀ A₀ : ℝ,
        ∀ μ αx α ε : ℝ, 1 ≤ μ → μ < μ₀ → 0 < ε → ε < ε₀ → X₀ ≤ αx → A₀ ≤ α →
        ∀ N nA : ℕ,
          |(U.queriesA N nA (α, αx, ε, μ) : ℝ) * ε / α - 3| ≤ δ ∧
          |(U.queriesB N nA (α, αx, ε, μ) : ℝ) * ε / α - 3| ≤ δ)) ∧
    -- (153)
    (∃ Est : QueryEstimator ℝ, ∃ C : ℝ, 0 < C ∧ ∃ α₀ : ℝ,
      (∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
          (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
          IsQLSInstance A b OA Ob → ∀ α : ℝ, vnorm ((A⁻¹)ᴴ *ᵥ normalize (solution A b)) ≤ α →
            2 / 3 ≤ Est.outcomeProb N nA α OA Ob (fun o =>
              1 / 4 ≤ vnorm (solution A b) / Est.est N nA α o ∧
              vnorm (solution A b) / Est.est N nA α o < 4)) ∧
      ∀ (N nA : ℕ) (α : ℝ), α₀ ≤ α →
        (Est.queriesA N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α) ∧
        (Est.queriesB N nA α : ℝ) ≤ C * α * Real.log α * Real.log (Real.log α)) := by sorry

end BeyondKappaQLS
