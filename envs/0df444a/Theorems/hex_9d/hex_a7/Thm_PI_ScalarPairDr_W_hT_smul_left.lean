-- Prove2me | Theorems.hex_9d.hex_a7.Thm_PI_ScalarPairDr_W_hT_smul_left
-- name    : PI.ScalarPairDr.W.hT_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:50:56.465732+00:00
-- url     : https://prove2.me/theorems/9da74fe5-679a-4bc5-830c-874248f943fa
-- title:
--   W: h T smul left
-- statement:
--   The W construction uses the h T smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/XLeOrthXplus.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/XLeOrthXplus.lean#L31-L32

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E)

theorem PI.ScalarPairDr.W.hT_smul_left (a : E) (x v : S.V) : S.hT (a • x) v = star a * S.hT x v := by sorry
