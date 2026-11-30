-- Prove2me | Theorems.hex_7e.hex_48.Thm_PI_SzEatI_W_Sc_le_b
-- name    : PI.SzEatI.W.Sc_le_b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:38.724128+00:00
-- url     : https://prove2.me/theorems/7e485847-1d25-51e7-a616-be74b0600da0
-- title:
--   W: Sc le b
-- statement:
--   The W construction uses the Sc le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L106-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L106-L134

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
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

theorem PI.SzEatI.W.Sc_le_b (hSz : Formalism.MainNotions.SizesAt L) (hbb : L.sc.b' ≤ L.sc.b) : L.Sc ≤ L.sc.b := by sorry
