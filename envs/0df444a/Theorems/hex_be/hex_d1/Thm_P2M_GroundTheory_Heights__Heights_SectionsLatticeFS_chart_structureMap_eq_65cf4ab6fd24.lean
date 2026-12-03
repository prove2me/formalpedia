-- Prove2me | Theorems.hex_be.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_chart_structureMap_eq_65cf4ab6fd24
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_chart_structureMap_eq_65cf4ab6fd24
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.523749+00:00
-- url     : https://prove2.me/theorems/bed1d91d-e7ae-53f0-91c0-19972ea7a01a
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS chart structure Map eq 65cf4ab6fd24: P2 M Ground Theory Heights  Heights Sections Lattice FS chart structure Map eq 65cf4ab6fd24
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS chart structure Map eq 65cf4ab6fd24 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS chart structure Map eq 65cf4ab6fd24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPNFlat.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPNFlat.lean#L20-L25

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_ae.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNFlat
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
open AlgebraicGeometry CategoryTheory GroundTheory.Arith.SchemeCoh MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_chart_structureMap_eq_65cf4ab6fd24 (A : Type u) [CommRing A] (N : ℕ) (j : Fin (N + 1)) :
    (HomogeneousLocalization.fromZeroRingHom (ProjSpace.grading A N)
        (Submonoid.powers (X j : MvPolynomial (Fin (N + 1)) A))).comp
        (algebraMap A (ProjSpace.grading A N 0)) =
      (ProjSpace.polyToChart A j).comp C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«chart_structureMap_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_chart_structureMap_eq_65cf4ab6fd24
