-- Prove2me | Theorems.hex_ce.hex_7e.Thm_PI_CoefExt_coord_baseChange
-- name    : PI.CoefExt.coord_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:25:46.065564+00:00
-- url     : https://prove2.me/theorems/ce7ecabc-0120-4936-a856-ab417dc4f9ce
-- title:
--   Coef Ext: coord base Change
-- statement:
--   The Coef Ext construction uses the coord base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/CoordBaseChange.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/CoordBaseChange.lean#L13-L24

import Mathlib
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W W₂ : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup W₂] [Module K W₂]

theorem PI.CoefExt.coord_baseChange {ι : Type} [DecidableEq ι] (b : Module.Basis ι K L) (f : W →ₗ[K] W₂) (x : L ⊗[K] W) :
    equivFinsuppOfBasisLeft b (f.baseChange L x)
      = Finsupp.mapRange f f.map_zero (equivFinsuppOfBasisLeft b x) := by sorry
