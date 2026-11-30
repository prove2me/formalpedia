-- Prove2me | Theorems.hex_70.hex_a7.Thm_PI_CntNotPosW_hr_sum
-- name    : PI.CntNotPosW.hr_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:47:17.510899+00:00
-- url     : https://prove2.me/theorems/70a7d7b4-2a76-4eb4-88da-0001eec17909
-- title:
--   Cnt Not Pos W: hr sum
-- statement:
--   The Cnt Not Pos W construction uses the hr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L32-L34

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E)

theorem PI.CntNotPosW.hr_sum {ι : Type} (s : Finset ι) (x : ι → S.V) (z : S.V) :
    S.hT z (∑ i ∈ s, x i) = ∑ i ∈ s, S.hT z (x i) := by sorry
