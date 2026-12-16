-- Prove2me | Theorems.hex_c2.hex_bc.Thm_GlobalTheory_bothRowsFromSiegelWeil
-- name    : GlobalTheory.bothRowsFromSiegelWeil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:58:40.569285+00:00
-- url     : https://prove2.me/theorems/c2bcfdc1-78d9-5403-a318-6b64a0418b6e
-- title:
--   Global Theory: both Rows From Siegel Weil
-- statement:
--   The Global Theory construction uses the both Rows From Siegel Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RanksFramesOfSiegelWeil.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RanksFramesOfSiegelWeil.lean#L13-L17

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_c7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeilStatement
import Definitions.hex_aa.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesClosedStatement
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesOfSiegelWeil
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory

theorem GlobalTheory.bothRowsFromSiegelWeil :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ (𝒞 : FamClass), Formalism.L2.TSel 𝒞 →
      (Closed 𝒞 fun Fm _ => PX.RanksF Fm 3 (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu) ∧
        Closed 𝒞 fun Fm _ => PX.TFrame Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu 3 := by sorry
