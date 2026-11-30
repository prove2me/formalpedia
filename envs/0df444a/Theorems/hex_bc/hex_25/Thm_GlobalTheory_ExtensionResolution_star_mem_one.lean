-- Prove2me | Theorems.hex_bc.hex_25.Thm_GlobalTheory_ExtensionResolution_star_mem_one
-- name    : GlobalTheory.ExtensionResolution.star_mem_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:40.46566+00:00
-- url     : https://prove2.me/theorems/bc2583d5-64d3-5ee5-8364-adf5c4f6b93d
-- title:
--   Extension Resolution: star mem one
-- statement:
--   The Extension Resolution construction uses the star mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsResolution.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsResolution.lean#L71-L76

import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ExtensionResolution

theorem GlobalTheory.ExtensionResolution.star_mem_one {E : Type} [Field E] [NumberField E] [StarRing E] (a : 𝓞 E) :
    star (algebraMap (𝓞 E) E a) ∈ (1 : Submodule (𝓞 E) E) := by sorry
