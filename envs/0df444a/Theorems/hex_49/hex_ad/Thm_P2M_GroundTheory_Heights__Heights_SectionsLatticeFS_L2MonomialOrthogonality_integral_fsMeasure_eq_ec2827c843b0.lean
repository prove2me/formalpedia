-- Prove2me | Theorems.hex_49.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_fsMeasure_eq_ec2827c843b0
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_fsMeasure_eq_ec2827c843b0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.655649+00:00
-- url     : https://prove2.me/theorems/49ad1fd3-177d-5595-a6a3-d2841334d211
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality integral fs Measure eq ec2827c843b0: P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality integral fs Measure eq ec2827c843b0 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality integral fs Measure eq ec2827c843b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L70-L78

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_fsMeasure_eq_ec2827c843b0 (f : CP N → ℂ) (hf : Continuous f) :
    ∫ x, f x ∂CP.fsMeasure N = ∫ z, (CP.fsVolumeDensity 0 z : ℂ) * f (CP.chartInv 0 z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«L2MonomialOrthogonality».«integral_fsMeasure_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_fsMeasure_eq_ec2827c843b0
