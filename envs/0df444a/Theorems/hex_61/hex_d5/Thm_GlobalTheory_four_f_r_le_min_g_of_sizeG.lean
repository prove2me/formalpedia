-- Prove2me | Theorems.hex_61.hex_d5.Thm_GlobalTheory_four_f_r_le_min_g_of_sizeG
-- name    : GlobalTheory.four_f_r_le_min_g_of_sizeG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:34:39.999432+00:00
-- url     : https://prove2.me/theorems/61d5176c-e2b2-5b16-82e1-7fd793f79937
-- title:
--   Global Theory: four f r le min g of size G
-- statement:
--   The Global Theory construction uses the four f r le min g of size G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourFRLeMinGOfSizeG.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourFRLeMinGOfSizeG.lean#L24-L37

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourFRLeMinGOfSizeG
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

theorem GlobalTheory.four_f_r_le_min_g_of_sizeG {D : D7} (L : SizeData₂ D) (h : SizeG L) : Formalism.MainNotions.PrimeDegreeVariant.LevelRatioBound D := by sorry
