-- Prove2me | Theorems.hex_65.hex_8d.Thm_GlobalTheory_Fc_R1_ZLAt_row_zL
-- name    : GlobalTheory.Fc.R1.ZLAt.row_zL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:28:11.954565+00:00
-- url     : https://prove2.me/theorems/658de1bb-ab50-5b0c-bd05-102bf7d8f344
-- title:
--   ZLAt: row z L
-- statement:
--   The ZLAt construction uses the row z L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LPrjSurjAt.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LPrjSurjAt.lean#L13-L17

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LPrjSurjective
import Definitions.hex_04.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LPrjSurjAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.R1 GlobalTheory.Fc.R1.ZLAt

theorem GlobalTheory.Fc.R1.ZLAt.row_zL : ∀ (Q : V4.Slot) (Lk : LkT Bundle), R1.PeriodAdmissibilityAtBundlePoints Q Lk → R1.LZeroConditionAtBundlePoints Q Lk := by sorry
