-- Prove2me | Theorems.hex_bb.hex_99.Thm_GlobalTheory_T_exists_arc_family_point_with_frames_of_laws
-- name    : GlobalTheory.T.exists_arc_family_point_with_frames_of_laws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:28:45.265396+00:00
-- url     : https://prove2.me/theorems/bb99e753-52ca-5b3c-b174-753e49690c12
-- title:
--   T: exists arc family point with frames of laws
-- statement:
--   The T construction uses the exists arc family point with frames of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcFamilyPointWithFramesOfLawsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcFamilyPointWithFramesOfLawsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ae.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcFamilyPointWithFramesOfLaws
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_c8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcFamilyPointWithFramesOfLawsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_arc_family_point_with_frames_of_laws : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → GlobalTheory.LN.ArcFamSt := by sorry
