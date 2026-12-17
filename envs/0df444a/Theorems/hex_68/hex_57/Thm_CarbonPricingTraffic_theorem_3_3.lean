-- Prove2me | Theorems.hex_68.hex_57.Thm_CarbonPricingTraffic_theorem_3_3
-- name    : CarbonPricingTraffic.theorem_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:34.626793+00:00
-- url     : https://prove2.me/theorems/6857593f-ad71-5df8-a64e-8c006d9aff4c
-- title:
--   Theorem 3.3 — every extremal budget vector is strictly implementable
-- statement:
--   Let $\tau$ be continuous on $F$ and all externality functions constant and nonnegative. Then every extremal budget vector $B$ is strictly implementable: there is $\lambda\in\mathbb R^J_{\ge0}$ such that some $x\in\mathrm{WE}(\lambda)$ respects $B$ and every $x\in\mathrm{WE}(\lambda)$ respects $B$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: Section 3 writes externality functions g : F → ℝ → constant factors g0 ≥ 0 (Section 2's model g_{i,p,j} : F → ℝ_{≥0}); reason: the Section 2 standing assumption applies; with factors of both signs Theorem 3.3 fails (two paths with g = (−1,1), (1,−1), demand 1, τ ≡ 0: B = (0,0) is extremal but no price makes every equilibrium respect it)
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.3, p. 12

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Theorem 3.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 3.3, p. 12). For continuous `τ` and constant `g`, every
extremal budget vector `B` is strictly implementable: there is `λ ∈ ℝ^J_{≥0}` such that some
`x ∈ WE(λ)` respects `B` and every `x ∈ WE(λ)` respects `B`.

**Formalization Note.** `τ` is continuous on `F`; the constant externality factors are
nonnegative (Section 2's model, `g_{i,p,j} ≥ 0`); with factors of both signs the statement fails
(see the item's differences). `Extremal` is the paper's notion (p. 12) over feasible budget
vectors in `ℝ^J_{≥0}`. -/
theorem theorem_3_3 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (B : J → ℝ) (hB : N.Extremal (Inst.constExt g0) B) :
    N.StrictlyImplementable τ (Inst.constExt g0) B := by sorry

end CarbonPricingTraffic
