-- Prove2me | Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
-- name    : ConstGapCircuits.CG.subgroupProjector_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:46.711671+00:00
-- url     : https://prove2.me/theorems/a8baa2ed-06f3-548f-b78e-24612a9d1104
-- title:
--   Haar averaging over a closed subgroup is the projector onto its invariant vectors
-- statement:
--   Let $G$ be a compact Hausdorff group, $K\le G$ a closed subgroup with Haar probability measure $\mu_K$ (pushed forward to $G$), and $\rho:G\to\mathrm U(d)$ a continuous unitary representation. The subgroup projector
--
--   $$\Pi(\rho|K)=\int_K\rho(k)\,d\mu_K(k)$$
--
--   satisfies
--
--   1. $\Pi(\rho|K)^2=\Pi(\rho|K)$ and $\Pi(\rho|K)^\dagger=\Pi(\rho|K)$;
--   2. $\rho(k)\Pi(\rho|K)=\Pi(\rho|K)$ for every $k\in K$;
--   3. $\Pi(\rho|K)v=v$ if and only if $\rho(k)v=v$ for all $k\in K$.
--
--   Thus $\Pi(\rho|K)$ is the orthogonal projector onto the $K$-invariant vectors, as recorded in (1.12) of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Section 1.4, eq. (1.12)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.subgroupProjector_spec {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : ClosedSubgroup G) (ρ : UnitaryRep G) :
    subgroupProjector K ρ * subgroupProjector K ρ = subgroupProjector K ρ ∧
    (subgroupProjector K ρ).IsHermitian ∧
    (∀ k ∈ K, ((ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * subgroupProjector K ρ = subgroupProjector K ρ) ∧
    (∀ v : Fin ρ.dim → ℂ, Matrix.mulVec (subgroupProjector K ρ) v = v ↔
      ∀ k ∈ K, (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) := by sorry

end ConstGapCircuits
