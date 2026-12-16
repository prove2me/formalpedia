-- Prove2me | Theorems.hex_6b.hex_2d.Thm_GlobalTheory_Fc_JOnBundle_row_jOn_of_row_hPA
-- name    : GlobalTheory.Fc.JOnBundle.row_jOn_of_row_hPA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:12.40478+00:00
-- url     : https://prove2.me/theorems/6b2d95bb-4b8c-5375-b42c-9b9cba852c0c
-- title:
--   JOn Bundle: row j On of row h PA
-- statement:
--   The JOn Bundle construction uses the row j On of row h PA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowJOnOfRowHPA.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowJOnOfRowHPA.lean#L12-L19

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_03.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowJOnOfRealisations
import Definitions.hex_82.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowJOnOfRowHPA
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.JOnBundle

theorem GlobalTheory.Fc.JOnBundle.row_jOn_of_row_hPA : ∀ (Q : V4.Slot) (Lk : LkT Bundle), R1.PeriodAdmissibilityAtBundlePoints Q Lk → R0.JInvariantConditionAtConstructedPoints Q Lk := by sorry
