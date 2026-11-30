-- Prove2me | Theorems.hex_d8.hex_da.Thm_GlobalTheory_four_f_r_le_k_pow_eight
-- name    : GlobalTheory.four_f_r_le_k_pow_eight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:34:48.427043+00:00
-- url     : https://prove2.me/theorems/d8dab3d7-6462-5719-8e6e-3cc081d7e689
-- title:
--   Global Theory: four f r le k pow eight
-- statement:
--   The Global Theory construction uses the four f r le k pow eight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourFRLeMinGOfSizeG.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourFRLeMinGOfSizeG.lean#L8-L22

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

theorem GlobalTheory.four_f_r_le_k_pow_eight (R : Ranks) : 4 * R.f * R.r ≤ R.k ^ 8 := by sorry
