-- Prove2me | Theorems.hex_8e.hex_6d.Thm_PI_CoefExt_finrank_iInf_ker_equiv
-- name    : PI.CoefExt.finrank_iInf_ker_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:31:59.975514+00:00
-- url     : https://prove2.me/theorems/8e6d8f93-9d26-4af9-b4f7-7d87c740a7c0
-- title:
--   Coef Ext: finrank i Inf ker equiv
-- statement:
--   The Coef Ext construction uses the finrank i Inf ker equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L29-L33

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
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
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] {ι : Type}

theorem PI.CoefExt.finrank_iInf_ker_equiv (e : X ≃ₗ[R] Y) (S : ι → X →ₗ[R] X) (S' : ι → Y →ₗ[R] Y)
    (h : ∀ g x, e (S g x) = S' g (e x)) :
    Module.finrank R (⨅ g, LinearMap.ker (S' g - LinearMap.id) : Submodule R Y)
      = Module.finrank R (⨅ g, LinearMap.ker (S g - LinearMap.id) : Submodule R X) := by sorry
