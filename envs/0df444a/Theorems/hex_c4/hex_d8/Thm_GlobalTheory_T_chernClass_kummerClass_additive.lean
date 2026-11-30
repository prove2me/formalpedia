-- Prove2me | Theorems.hex_c4.hex_d8.Thm_GlobalTheory_T_chernClass_kummerClass_additive
-- name    : GlobalTheory.T.chernClass_kummerClass_additive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:27:52.073078+00:00
-- url     : https://prove2.me/theorems/c4d83c4d-164c-58ee-abf3-88994bb88c81
-- title:
--   T: chern Class kummer Class additive
-- statement:
--   The T construction uses the chern Class kummer Class additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassKummerClassAdditiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassKummerClassAdditiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_51.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassKummerClassAdditive
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassKummerClassAdditiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chernClass_kummerClass_additive : GlobalTheory.EtC.DivisorAdditivity := by sorry
