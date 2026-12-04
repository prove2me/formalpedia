-- Prove2me | Theorems.hex_cd.hex_5c.Thm_PI_UnitaryDimensionFormula_ja_integral
-- name    : PI.UnitaryDimensionFormula.ja_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:26:13.011395+00:00
-- url     : https://prove2.me/theorems/cd5ce427-ec8f-5f12-a8bf-d5f612972151
-- title:
--   Unitary Dimension Formula: ja integral
-- statement:
--   The Unitary Dimension Formula construction uses the ja integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAJacE.lean#L37-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAJacE.lean#L37-L61

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.MainNotions.S Polynomial
open PI PI.UnitaryDimensionFormula
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PI.UnitaryDimensionFormula.ja_integral (m : IntAf F E) : IsIntegral (jaT F E) m := by sorry
