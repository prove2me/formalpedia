-- Prove2me | Theorems.hex_9c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_isReduced_homogeneousLocalization_20bb11875882
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_isReduced_homogeneousLocalization_20bb11875882
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:54.211293+00:00
-- url     : https://prove2.me/theorems/9cc81c4c-57fd-59e6-aa39-0af3630bfc3f
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS is Reduced homogeneous Localization 20bb11875882: P2 M Ground Theory Heights  Heights Sections Lattice FS is Reduced homogeneous Localization 20
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS is Reduced homogeneous Localization 20bb11875882 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS is Reduced homogeneous Localization 20bb11875882 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPNReduced.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPNReduced.lean#L13-L20

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_44.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNReduced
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
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_isReduced_homogeneousLocalization_20bb11875882 {ι R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommMonoid ι] [DecidableEq ι] {𝒜 : ι → Submodule R A}
    [GradedAlgebra 𝒜] {S : Submonoid A} [IsReduced (Localization S)] :
    IsReduced (HomogeneousLocalization 𝒜 S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«isReduced_homogeneousLocalization» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_isReduced_homogeneousLocalization_20bb11875882
