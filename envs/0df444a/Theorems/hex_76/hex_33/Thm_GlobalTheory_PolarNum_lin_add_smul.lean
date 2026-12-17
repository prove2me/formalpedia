-- Prove2me | Theorems.hex_76.hex_33.Thm_GlobalTheory_PolarNum_lin_add_smul
-- name    : GlobalTheory.PolarNum.lin_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:13.073628+00:00
-- url     : https://prove2.me/theorems/7633c409-6b31-50fb-a466-22ea4133b024
-- title:
--   Polar Num: lin add smul
-- statement:
--   The Polar Num construction uses the lin add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinAddSmul.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinAddSmul.lean#L10-L15

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinAddSmul
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt GlobalTheory.Mean4O
open scoped Classical
open GlobalTheory GlobalTheory.PolarNum

theorem GlobalTheory.PolarNum.lin_add_smul {κ : Type} [Fintype κ] (a b : κ → ℝ) (t : ℝ) :
    lin (b + t • a) = C t * lin a + lin b := by sorry
