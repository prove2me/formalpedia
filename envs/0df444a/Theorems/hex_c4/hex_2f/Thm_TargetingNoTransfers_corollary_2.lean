-- Prove2me | Theorems.hex_c4.hex_2f.Thm_TargetingNoTransfers_corollary_2
-- name    : TargetingNoTransfers.corollary_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:11.755843+00:00
-- url     : https://prove2.me/theorems/c42fb1ba-681b-5784-b547-3ddb00d17c1d
-- title:
--   Corollary 2 — two symmetric goods: optimality iff (10) for every z ∈ [0, 1/2); sufficient if tλ(1−t, t) is non-decreasing
-- statement:
--   Let $N=2$, let the primitives satisfy the standing assumptions with $g$ and $\lambda$ exchangeable and $s_1=s_2$. Then
--   1. the pure option mechanism is optimal if and only if for every $z\in[0,1/2)$, $E[\lambda(\Theta)(\min_i\Theta_i-z)\mid\min_i\Theta_i\ge z]\le(1-2z)\,E[\lambda(\Theta)\max_i\Theta_i]$ (10);
--   2. in particular it is optimal if $t\lambda(1-t,t)$ is non-decreasing in $t\in[1/2,1]$.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism is optimal → PureIsOptimal P: a pure option mechanism exists and every pure option mechanism solves Problem 1; reason: by Fact 1 the mechanism exists and all tie-breakings are feasible with equal welfare, so this is the paper's phrase
--   - encoding: two goods, types θ = (1 − θ₂, θ₂), θ₂ ∈ [0, 1] → N = 2, goods Fin 2 (index 1 is good 2), θ₂ = θ 1, θ⁰₂ = theta0 q 1; reason: Lean convention; same instances
--   - reading: g and λ exchangeable → g and λ invariant under every coordinate permutation, m-a.e. on Γ; reason: g and λ are densities/conditional expectations defined up to null sets; for g this is exchangeability of G
--   - encoding: E[X | A] for an event A → E[X 1_A] / P(A); reason: P(min_i Θ_i ≥ z) > 0 for z < 1/2 under Assumption 1
--   - reading: t λ(1 − t, t) non-decreasing in t ∈ [1/2, 1] → monotonicity of the given version P.lam on the segment; reason: λ is a fixed function in the statement
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Corollary 2, p. 24

import Mathlib
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions
import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods

open MeasureTheory

namespace TargetingNoTransfers

/-- **Corollary 2** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Corollary 2, p. 24). Suppose `g` and `λ` are exchangeable and
`s_1 = s_2`. Then the pure option mechanism is optimal if and only if, for every `z ∈ [0, 1/2)`,
`E[λ(Θ)(min_i Θ_i − z) ∣ min_i Θ_i ≥ z] ≤ (1 − 2z) E[λ(Θ) max_i Θ_i]` (10). In particular this
holds if `t λ(1 − t, t)` is non-decreasing in `t ∈ [1/2, 1]`.

**Formalization Note.** `N = 2`; `Θ ∼ G`; `E[X ∣ A] = E[X 1_A]/P(A)` (`P(min Θ ≥ z) > 0` for
`z < 1/2` under Assumption 1). The monotonicity is of the given version `λ` on the segment.
-/
theorem corollary_2 (P : Primitives 2) (hP : P.Standing) (hg : IsExchangeable P.g)
    (hlam : IsExchangeable P.lam) (hs : P.s 0 = P.s 1) :
    (PureIsOptimal P ↔ ∀ z : ℝ, 0 ≤ z → z < 1 / 2 →
      (∫ θ in {θ : Pt 2 | z ≤ min (θ 0) (θ 1)}, P.lam θ * (min (θ 0) (θ 1) - z) ∂P.G) /
          (P.G {θ : Pt 2 | z ≤ min (θ 0) (θ 1)}).toReal ≤
        (1 - 2 * z) * ∫ θ, P.lam θ * max (θ 0) (θ 1) ∂P.G) ∧
    (MonotoneOn (fun t : ℝ => t * P.lam (mk ![1 - t, t])) (Set.Icc (1 / 2) 1) →
      PureIsOptimal P) := by sorry

end TargetingNoTransfers
