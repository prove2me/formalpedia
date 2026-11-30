-- Prove2me | Theorems.hex_50.hex_c8.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_any_residue_field_of_module_baseChange_of_big_residue_ext
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.any_residue_field_of_module_baseChange_of_big_residue_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:18:59.246465+00:00
-- url     : https://prove2.me/theorems/50c8f344-b56b-565e-8e7f-d82aedaa401b
-- title:
--   ring Data Objects: any residue field of module base Change of big residue ext
-- statement:
--   The ring Data Objects construction uses the any residue field of module base Change of big residue ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/LemmaFiveThreeExtensionOfModule.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/LemmaFiveThreeExtensionOfModule.lean#L71-L75

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Definitions.hex_e3.hex_4c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SpanSingle
import Definitions.hex_ac.hex_09.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_BigRes
import Definitions.hex_0a.hex_29.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_LemmaFiveThreeExtensionOfModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.any_residue_field_of_module_baseChange_of_big_residue_ext (hM : StatModuleBc) (hE : StatBigResidueExt) : LemmaFiveThreeAnyResidueField := by sorry
