-- Prove2me | Theorems.hex_66.hex_5e.Thm_PI_UnitaryDimensionFormula_gamma_one_eq_card
-- name    : PI.UnitaryDimensionFormula.gamma_one_eq_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:08:39.608148+00:00
-- url     : https://prove2.me/theorems/665e933b-75e3-55d4-8962-fa37f533cb76
-- title:
--   Unitary Dimension Formula: gamma one eq card
-- statement:
--   The Unitary Dimension Formula construction uses the gamma one eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean#L78-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean#L78-L115

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem PI.UnitaryDimensionFormula.gamma_one_eq_card (hU : UniSub) (TR : TypedRed X) :
    Gam1 TR = (Nat.card (Iof TR ⧸ Uprod hU TR) : ℝ) := by sorry
