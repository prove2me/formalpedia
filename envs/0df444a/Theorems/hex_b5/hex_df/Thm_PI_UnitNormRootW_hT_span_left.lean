-- Prove2me | Theorems.hex_b5.hex_df.Thm_PI_UnitNormRootW_hT_span_left
-- name    : PI.UnitNormRootW.hT_span_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:52:13.069946+00:00
-- url     : https://prove2.me/theorems/b5df948b-f2f8-540c-b14d-a87cd44f571f
-- title:
--   Unit Norm Root W: h T span left
-- statement:
--   The Unit Norm Root W construction uses the h T span left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitNormRoot/UnitNormRootMain.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitNormRoot/UnitNormRootMain.lean#L12-L18

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_78.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitNormRoot_UnitNormRootMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitNormRootW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.UnitNormRootW.hT_span_left (S : HSpace E) {s : Set S.V} {y : S.V} (hy : ∀ a ∈ s, S.hT a y = 0)
    {x : S.V} (hx : x ∈ Submodule.span E s) : S.hT x y = 0 := by sorry
