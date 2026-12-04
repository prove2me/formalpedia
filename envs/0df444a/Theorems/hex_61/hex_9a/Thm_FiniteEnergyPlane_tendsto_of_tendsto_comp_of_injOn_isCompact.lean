-- Prove2me | Theorems.hex_61.hex_9a.Thm_FiniteEnergyPlane_tendsto_of_tendsto_comp_of_injOn_isCompact
-- name    : FiniteEnergyPlane.tendsto_of_tendsto_comp_of_injOn_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:00:40.938389+00:00
-- url     : https://prove2.me/theorems/619ae97a-33e4-5dc2-bed4-165d195ea296
-- title:
--   Convergence lifts through a continuous injective map on a compact set
-- statement:
--   Let $f:X\to Y$ be continuous and injective on a compact set $K\subseteq X$, with $Y$ Hausdorff. Let $w:\alpha\to X$ take values in $K$, let $z\in K$, and let $l$ be a filter on $\alpha$. If $f(w(a))\to f(z)$ along $l$, then $w(a)\to z$ along $l$.
--
--   A reusable topological fact: points of a compactly embedded set can be tracked through the embedding.
--
--   **Formalization Note** Continuity and injectivity are `ContinuousOn f K` and `Set.InjOn f K`; convergence is `Filter.Tendsto` to `𝓝`.
-- source:
--   Standard point-set topology (a continuous injection from a compact space into a Hausdorff space is an embedding); used for U. Hryniewicz, J. Symplectic Geom. 12 (2014), arXiv:1105.2077, Lemma 3.5

import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

namespace FiniteEnergyPlane

open Filter Topology

/-- Convergence in the image of a compact set under a continuous injective map lifts back: if `f`
is continuous and injective on a compact set `K` with Hausdorff target, `w` takes values in `K`,
`z ∈ K`, and `f ∘ w → f z` along a filter, then `w → z` along that filter. -/
theorem tendsto_of_tendsto_comp_of_injOn_isCompact {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) {l : Filter α} {w : α → X}
    (hw : ∀ a, w a ∈ K) {z : X} (hz : z ∈ K) (h : Tendsto (fun a => f (w a)) l (𝓝 (f z))) :
    Tendsto w l (𝓝 z) := by
  sorry

end FiniteEnergyPlane
