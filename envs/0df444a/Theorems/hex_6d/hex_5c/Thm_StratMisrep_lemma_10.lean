-- Prove2me | Theorems.hex_6d.hex_5c.Thm_StratMisrep_lemma_10
-- name    : StratMisrep.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:37.39999+00:00
-- url     : https://prove2.me/theorems/6d5c75f6-e1d1-590f-8308-b3912d9a4a9b
-- title:
--   Lemma 10 — in large replicated economies $U_{\alpha,z}(\tilde\theta^{(1)})>Q_{E,z}(\tilde\theta^{(1)})$ (corrected: $\tilde\theta^{(1)}\in\Theta$)
-- statement:
--   Assume Assumption 1, $\alpha \in (0,1)$, fixed integers $n > k > 0$, and let $\epsilon_0$ be such that some $\epsilon_1, \epsilon_2$ satisfy the conditions of the proof (p. 39), and assume $\tilde\theta^{(1)} \ge \underline\theta$. Then for every sufficiently large $z$, every optimal contest $(Q_{\alpha,z}, U_{\alpha,z})$ of the economy with $zn$ agents and $zk$ items satisfies $U_{\alpha,z}(\tilde\theta^{(1)}) > Q_{E,z}(\tilde\theta^{(1)})$, where $\tilde\theta^{(1)} = \theta_c - \epsilon_0 - \sqrt{8\epsilon_0\bar\beta_1/(\eta\underline\beta_1)}$.
--
--   Differences from the source:
--   - correction: ϵ₀, ϵ₁, ϵ₂ > 0 any numbers satisfying the five conditions of p. 39 → additionally θ̃⁽¹⁾ ≥ θ̲; reason: the five conditions do not force θ̃⁽¹⁾ ∈ Θ (small α and η allow ϵ₂, and with it ϵ₀ + √(8ϵ₀β̄₁/(ηβ̲₁)), to exceed θ_c − θ̲ when k/n is close to 1), and below Θ the utility U is not defined, so the printed conclusion is meaningless there (in Lean it would constrain an arbitrary value); θ̃⁽¹⁾ < θ_c ≤ θ̄ always; excluded cases: exactly θ̃⁽¹⁾ < θ̲
--   - reading: Lemma 10 for θ̃⁽¹⁾ depending on ϵ₀ → for every ϵ₀ for which ϵ₁, ϵ₂ satisfying the conditions exist; reason: the proof fixes 'any numbers such that' the conditions hold (p. 39); footnote 18 shows such numbers exist
--   - reading: the optimal contest (Q_{α,z}, U_{α,z}) → every optimal solution of (P̂_α) with (n, k) := (zn, zk), Q_E := Q_{E,z}; reason: Section 4.2 replicates agents and items; the proof treats an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 10, p. 37 (constants p. 39)

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_c8.hex_a3.Def_StratMisrep_Replica
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1
import Definitions.hex_bf.hex_f4.Def_StratMisrep_Lemma10Params

namespace StratMisrep

/-- **Lemma 10** (arXiv:2603.04173v1, Lemma 10, p. 37; corrected: `θ̃⁽¹⁾ ∈ Θ`). Under
Assumption 1, for `α ∈ (0, 1)`, fixed integers `n > k > 0` and `ϵ₀` admitting `ϵ₁, ϵ₂` as in the
proof (p. 39) and `θ̃⁽¹⁾ ≥ θ̲`: for every sufficiently large `z`, every optimal contest
`(Q_{α,z}, U_{α,z})` of the economy with `z·n` agents and `z·k` items satisfies
`U_{α,z}(θ̃⁽¹⁾) > Q_{E,z}(θ̃⁽¹⁾)`, where `θ̃⁽¹⁾ = θ_c − ϵ₀ − √(8ϵ₀β̄₁/(ηβ̲₁))`.

**Formalization Note** The conditions of p. 39 do not force `θ̃⁽¹⁾ ∈ Θ` (small `α` and `η`
allow `ϵ₀ + √(8ϵ₀β̄₁/(ηβ̲₁)) > θ_c − θ̲`); below `Θ` the utility `U` is not defined and the printed
conclusion has no meaning. The added premise `θ̲ ≤ θ̃⁽¹⁾` excludes exactly those cases
(`θ̃⁽¹⁾ < θ_c ≤ θ̄` always holds). -/
theorem lemma_10 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (b1lo b1hi b2 : ℝ) (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (θc : ℝ) (hθc : IsCutoff D n k θc) (ε0 : ℝ)
    (hε0 : ∃ ε1 ε2 : ℝ, Lemma10Consts η α b1lo b1hi ε0 ε1 ε2)
    (hθ : D.lo ≤ thetaTilde1 η b1lo b1hi θc ε0) :
    ∃ Z : ℕ, ∀ z ≥ Z, ∀ Q U : ℝ → ℝ, IsOptimal D η α (z * n) (z * k) Q U →
      QEz D n k z (thetaTilde1 η b1lo b1hi θc ε0) < U (thetaTilde1 η b1lo b1hi θc ε0) := by sorry

end StratMisrep
