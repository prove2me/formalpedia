-- Prove2me | Theorems.hex_72.hex_dc.Thm_PI_UnitNormRootW_hT_span_right
-- name    : PI.UnitNormRootW.hT_span_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:55:24.63871+00:00
-- url     : https://prove2.me/theorems/72dc5afe-1d9e-47d0-98ef-db8b19e1a9cc
-- title:
--   Unit Norm Root W: h T span right
-- statement:
--   The Unit Norm Root W construction uses the h T span right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitNormRoot/UnitNormRootMain.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitNormRoot/UnitNormRootMain.lean#L20-L26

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

theorem PI.UnitNormRootW.hT_span_right (S : HSpace E) {s : Set S.V} {x : S.V} (hx : ∀ a ∈ s, S.hT x a = 0)
    {y : S.V} (hy : y ∈ Submodule.span E s) : S.hT x y = 0 := by sorry
