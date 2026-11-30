-- Prove2me | Theorems.hex_91.hex_5b.Thm_PI_CntNotPosW_hl_add
-- name    : PI.CntNotPosW.hl_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:11:48.203639+00:00
-- url     : https://prove2.me/theorems/915baa1b-0260-40d3-9521-ecaa16189bea
-- title:
--   Cnt Not Pos W: hl add
-- statement:
--   The Cnt Not Pos W construction uses the hl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L19-L20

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

theorem PI.CntNotPosW.hl_add (x y z : S.V) : S.hT (x + y) z = S.hT x z + S.hT y z := by sorry
