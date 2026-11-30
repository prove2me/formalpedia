-- Prove2me | Theorems.hex_ca.hex_25.Thm_GlobalTheory_torus_isAffineHom_and_splits_finite
-- name    : GlobalTheory.torus_isAffineHom_and_splits_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:52:22.364701+00:00
-- url     : https://prove2.me/theorems/ca254272-4bed-4e35-a93b-633446c9d2ac
-- title:
--   Global Theory: torus is Affine Hom and splits finite
-- statement:
--   The Global Theory construction uses the torus is Affine Hom and splits finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusIsAffineHomAndSplitsFinite.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusIsAffineHomAndSplitsFinite.lean#L14-L33

import Mathlib
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_d2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineHomOfIsAffineHomPullbackSndOfFpqc
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialise
import Definitions.hex_fd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusIsAffineHomAndSplitsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.torus_isAffineHom_and_splits_finite : NaSt.{0} := by sorry
