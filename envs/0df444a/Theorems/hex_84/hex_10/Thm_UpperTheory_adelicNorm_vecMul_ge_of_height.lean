-- Prove2me | Theorems.hex_84.hex_10.Thm_UpperTheory_adelicNorm_vecMul_ge_of_height
-- name    : UpperTheory.adelicNorm_vecMul_ge_of_height
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:37.193816+00:00
-- url     : https://prove2.me/theorems/84108d16-8b74-59e2-84d2-79414676c69a
-- title:
--   Upper Theory: adelic Norm vec Mul ge of height
-- statement:
--   The Upper Theory construction uses the adelic Norm vec Mul ge of height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AdelicNormVecMulGeOfHeight.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AdelicNormVecMulGeOfHeight.lean#L87-L94

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_20.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicNormVecMulGeOfHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb

theorem UpperTheory.adelicNorm_vecMul_ge_of_height :
    UpperTheory.V.Fb.VecLower := by sorry
