-- Prove2me | Theorems.hex_4f.hex_67.Thm_RiskBasedADL_shortfall_convex_piecewise_affine
-- name    : RiskBasedADL.shortfall_convex_piecewise_affine
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:33.95118+00:00
-- url     : https://prove2.me/theorems/4f6700e7-d319-524b-88f7-e4e963c7d3e5
-- title:
--   Lemma A.1 — shortfall and loss are convex, piecewise affine, nondecreasing in the price
-- statement:
--   Under the standing Assumptions 2.1–2.2, for each account $i$:
--   1. $\sigma_i(x_i,p)$ is convex and piecewise affine in $x_i$ for fixed $p$, and in $p$ for fixed $x_i$.
--   2. For $x_i\in[0,q_i]$ the map $p\mapsto\sigma_i(x_i,p)$ is nondecreasing.
--
--   Consequently, for each $p$ the map $x\mapsto L(x,p)$ is convex and piecewise affine on $\mathbb R^n$. For each $x$ the map $p\mapsto L(x,p)$ is convex and piecewise affine, and it is nondecreasing when $0\le x_i\le q_i$ for all $i$. "Piecewise affine" means that finitely many convex polyhedra cover the domain and the function is affine on each of them.
--
--   Differences from the source:
--   - reading: "for each x the map p ↦ L(x, p) is … nondecreasing" → monotonicity for every x with 0 ≤ xᵢ ≤ qᵢ; reason: part (ii) gives monotonicity only for xᵢ ∈ [0, qᵢ]; for xᵢ > qᵢ the slope qᵢ − xᵢ is negative and the claim fails
--   - reading: "piecewise affine" (undefined in the paper) → published IsPiecewiseLinearOn f univ: finitely many convex polyhedra cover the domain and f is affine on each; reason: the standard meaning, and the one the proof uses (σᵢ is the maximum of two affine functions)
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.1, p. 38

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_62.hex_4f.Def_StochasticProg_RecourseKKT_IsPiecewiseLinearOn

open StochasticProg.RecourseKKT

namespace RiskBasedADL

/-- **Lemma A.1** (arXiv:2603.15963v2, Lemma A.1, p. 38). For each account `i`, (i) the shortfall `σᵢ(xᵢ, p)` is
convex and piecewise affine in each argument, and (ii) for every `xᵢ ∈ [0, qᵢ]` the map
`p ↦ σᵢ(xᵢ, p)` is nondecreasing. Consequently, for each `p` the loss `x ↦ L(x, p)` is convex and
piecewise affine, and for each `x` the map `p ↦ L(x, p)` is convex, piecewise affine and
nondecreasing.

**Formalization Note** "Piecewise affine" is the published `IsPiecewiseLinearOn f univ`: finitely
many convex polyhedra cover the domain and `f` is affine on each. The monotonicity of
`p ↦ L(x, p)` is stated for `x` with `0 ≤ xᵢ ≤ qᵢ`, the range on which (ii) applies (for
`xᵢ > qᵢ` it fails). Assumptions 2.1–2.2 are the standing assumptions of Section 2. -/
theorem shortfall_convex_piecewise_affine {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22) :
    (∀ i : Fin n,
      (∀ p : ℝ, ConvexOn ℝ Set.univ (fun x => M.shortfall i x p) ∧
        IsPiecewiseLinearOn (fun x => M.shortfall i x p) Set.univ) ∧
      (∀ x : ℝ, ConvexOn ℝ Set.univ (fun p => M.shortfall i x p) ∧
        IsPiecewiseLinearOn (fun p => M.shortfall i x p) Set.univ)) ∧
    (∀ i : Fin n, ∀ x ∈ Set.Icc 0 (M.q i), Monotone (fun p => M.shortfall i x p)) ∧
    (∀ p : ℝ, ConvexOn ℝ Set.univ (fun x => M.loss x p) ∧
      IsPiecewiseLinearOn (fun x => M.loss x p) Set.univ) ∧
    (∀ x : Fin n → ℝ, ConvexOn ℝ Set.univ (fun p => M.loss x p) ∧
      IsPiecewiseLinearOn (fun p => M.loss x p) Set.univ) ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ M.q i) → Monotone (fun p => M.loss x p)) := by sorry

end RiskBasedADL
