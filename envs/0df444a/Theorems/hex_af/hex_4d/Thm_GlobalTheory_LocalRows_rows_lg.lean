-- Prove2me | Theorems.hex_af.hex_4d.Thm_GlobalTheory_LocalRows_rows_lg
-- name    : GlobalTheory.LocalRows.rows_lg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:13:13.339851+00:00
-- url     : https://prove2.me/theorems/af4df816-7b6f-5e3c-bba7-e1e0822cf69e
-- title:
--   Local Rows: rows lg
-- statement:
--   The Local Rows construction uses the rows lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AtChoice.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AtChoice.lean#L28-L29

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_e2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowOfFiniteDim
import Definitions.hex_52.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffK0Closed
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesOfSiegelWeil
import Definitions.hex_2a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsFinDimLink
import Definitions.hex_02.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowPositivityOfSiegelWeil
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtChoice
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.Cp
open GlobalTheory GlobalTheory.LocalRows

theorem GlobalTheory.LocalRows.rows_lg : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ (KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (Lk : LkT Bundle), (Lg1 KP Q Q' fun S => R1.LpSelectionAtBundlePoints S Lk) ∧ (Lg1 KP Q Q' fun S => R1.IntegralSelectionAtBundlePoints S Lk) ∧ Lg1 KP Q Q' fun S => R1.TorsionFreenessAtBundlePoints S Lk := by sorry
