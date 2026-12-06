-- Prove2me | Theorems.hex_95.hex_73.Thm_GlobalTheory_Ex_arcFam
-- name    : GlobalTheory.Ex.arcFam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:14:37.093325+00:00
-- url     : https://prove2.me/theorems/957319cb-aaac-574b-9401-5a3ec7746d54
-- title:
--   Ex: arc Fam
-- statement:
--   The Ex construction uses the arc Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcFamilyPointWithFramesOfLaws.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsArcFamilyPointWithFramesOfLaws.lean#L20-L44

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExtendValuation
import Definitions.hex_46.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubring
import Definitions.hex_d1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraitsStatement
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeIffOfFinite
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFramePull
import Definitions.hex_ae.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcFamilyPointWithFramesOfLaws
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
open GlobalTheory GlobalTheory.Ex

theorem GlobalTheory.Ex.arcFam : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt →
    ThetaUnifAV → GlobalTheory.LN.ArcFamSt := by sorry
