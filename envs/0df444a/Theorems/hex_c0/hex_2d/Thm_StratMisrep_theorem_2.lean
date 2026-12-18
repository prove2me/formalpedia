-- Prove2me | Theorems.hex_c0.hex_2d.Thm_StratMisrep_theorem_2
-- name    : StratMisrep.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:24.013793+00:00
-- url     : https://prove2.me/theorems/c02d6dea-c8e8-51bf-a80c-ffd02d94a3e4
-- title:
--   Theorem 2 — convergence of contest format: three-region form for large $n$, no-tension region $\to\Theta$
-- statement:
--   Let $k = 1$. Under Assumption 1, for every $\alpha \in (0,1)$ there is $N$ such that for every $n \ge N$ every optimal contest with $n$ agents takes the form of Proposition 1. Moreover, as $n \to \infty$ the no-tension region converges to the entire type space: for any optimal contests $(Q_{\alpha,n}, U_{\alpha,n})$, $n \ge N$, with cutoffs $\theta^{(1)}_n \le \theta^{(2)}_n$ of that form, $\theta^{(1)}_n \to \bar\theta$.
--
--   Differences from the source:
--   - reading: as n goes to infinity, the no-tension region converges to the entire type space → for every choice of optimal contests (Q_{α,n}, U_{α,n}), n ≥ N, and of Proposition 1 cutoffs witnessing their form, θ⁽¹⁾_n → θ̄; reason: the no-tension region of that form is (θ̲, θ⁽¹⁾_n); the proof (p. 33) shows θ⁽¹⁾_n → θ̄
--   - reading: the optimal contest / (Q, U) is optimal → every optimal solution (Q, U) of (P̂_α) for the stated (n, k) (IsOptimal: admissible and objective ≥ that of every admissible pair); reason: Lemma 3 reduces the design problem to (P̂_α) (p. 10); the proofs treat an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Theorem 2, p. 15

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

namespace StratMisrep

open Filter Topology

/-- **Theorem 2 (convergence of contest format)** (arXiv:2603.04173v1, Theorem 2, p. 15). Let
`k = 1`. Under Assumption 1, for every `α ∈ (0, 1)` there is `N` such that for every `n ≥ N` every
optimal contest with `n` agents takes the form of Proposition 1; moreover, as `n → ∞` the
no-tension region converges to the entire type space: for any optimal contests
`(Q_{α,n}, U_{α,n})`, `n ≥ N`, with cutoffs `θ⁽¹⁾_n ≤ θ⁽²⁾_n` of that form, `θ⁽¹⁾_n → θ̄`. -/
theorem theorem_2 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N : ℕ,
      (∀ n ≥ N, ∀ Q U : ℝ → ℝ, IsOptimal D η α n 1 Q U → ∃ θ1 θ2 : ℝ, PropOneForm D η n 1 Q U θ1 θ2) ∧
      ∀ (Qs Us : ℕ → ℝ → ℝ) (t1 t2 : ℕ → ℝ),
        (∀ n ≥ N, IsOptimal D η α n 1 (Qs n) (Us n) ∧ PropOneForm D η n 1 (Qs n) (Us n) (t1 n) (t2 n)) →
          Tendsto t1 atTop (𝓝 D.hi) := by sorry

end StratMisrep
