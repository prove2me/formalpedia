-- Prove2me | Theorems.hex_55.hex_cd.Thm_ConstGapCircuits_CG_moment_average
-- name    : ConstGapCircuits.CG.moment_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:01:59.487414+00:00
-- url     : https://prove2.me/theorems/55cd9079-737a-5e8c-aa1d-54e0ca6dc90e
-- title:
--   Moment operator of a uniform mixture
-- statement:
--   Let $G$ be a compact Hausdorff group, $\mu_1,\dots,\mu_L$ probability measures on $G$ indexed by a finite type, and $\rho$ a continuous unitary representation. For the uniform mixture $\Sigma=\frac1L\sum_i\mu_i$,
--
--   $$M(\Sigma,\rho)=\frac1L\sum_{i}M(\mu_i,\rho).$$
--
--   This is the averaging rule used for $\Sigma$ in Remark 1.18 and for $\nu_{\mathrm{RPR}}$ in (1.22) of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Remark 1.18, eqs. (1.19), (1.22)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.moment_average {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {ι : Type} [Fintype ι] (μ : ι → MeasureTheory.Measure G)
    (hμ : ∀ i, MeasureTheory.IsProbabilityMeasure (μ i)) (ρ : UnitaryRep G) :
    moment ((Fintype.card ι : ENNReal)⁻¹ • ∑ i, μ i) ρ =
      (Fintype.card ι : ℂ)⁻¹ • ∑ i, moment (μ i) ρ := by sorry

end ConstGapCircuits
