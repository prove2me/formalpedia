-- Prove2me | Theorems.hex_d9.hex_6c.Thm_GlobalTheory_CharLogOfChar_coeff_single_expOf
-- name    : GlobalTheory.CharLogOfChar.coeff_single_expOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T15:59:54.052998+00:00
-- url     : https://prove2.me/theorems/d96c29ca-8020-5266-87b1-067cc37b8cb3
-- title:
--   Char Log Of Char: coeff single exp Of
-- statement:
--   The Char Log Of Char construction uses the coeff single exp Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartCharacterIsLogarithm.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartCharacterIsLogarithm.lean#L104-L111

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_29.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCharacterIsLogarithm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharLogOfChar
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth GlobalTheory.FormalCalc
variable {C : Type} [Field C]
variable {d : ℕ}
variable [CharZero C]
variable {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.CharLogOfChar.coeff_single_expOf (G : LogFGL v d) (a i : Fin d) :
    coeff (Finsupp.single i 1) (expOf G a) = if a = i then 1 else 0 := by sorry
