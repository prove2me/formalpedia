-- Prove2me | Theorems.hex_5b.hex_e6.Thm_PI_SzEatI_W_x_one_le
-- name    : PI.SzEatI.W.x_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:44:30.498483+00:00
-- url     : https://prove2.me/theorems/5be6bf49-857f-4d5d-8b7c-c5649e99665b
-- title:
--   W: x one le
-- statement:
--   The W construction uses the x one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L13-L13

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)

theorem PI.SzEatI.W.x_one_le : 1 ≤ L.sc.x := by sorry
