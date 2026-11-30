-- Prove2me | Theorems.hex_6b.hex_f1.Thm_GlobalTheory_SignedHC_Model_degenerate
-- name    : GlobalTheory.SignedHC.Model.degenerate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:21.124521+00:00
-- url     : https://prove2.me/theorems/6bf13495-018a-50d7-9bc1-405aa6f1bcef
-- title:
--   Model: degenerate
-- statement:
--   The Model construction uses the degenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L52-L54

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model

theorem GlobalTheory.SignedHC.Model.degenerate : ¬ StrictInterlace ∅ ∅ ∧ StrictInterlace {0} ∅ ∧ ncGap ∅ = ⊤ ∧
    ncGap {(0, true), (0, false)} = ((0 : ℚ) : WithTop ℚ) ∧ ¬ HeInterlace {(0, true), (0, false)} ∅ ∧
    ¬ HeInterlace {(1, true), (0, true)} {(0, true)} ∧ ¬ HeInterlace {(1, true), (0, true)} ∅ := by sorry
