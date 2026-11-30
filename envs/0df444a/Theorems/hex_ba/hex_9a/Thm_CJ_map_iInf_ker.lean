-- Prove2me | Theorems.hex_ba.hex_9a.Thm_CJ_map_iInf_ker
-- name    : CJ.map_iInf_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:48:37.978382+00:00
-- url     : https://prove2.me/theorems/ba9a03fa-8370-46a2-acbd-2ef68facac3e
-- title:
--   CJ: map i Inf ker
-- statement:
--   The CJ construction uses the map i Inf ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean#L104-L117

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

theorem CJ.map_iInf_ker {J : Type} (e : X ≃ₗ[R] Y) (N : J → X →ₗ[R] X) (N' : J → Y →ₗ[R] Y)
    (h : ∀ j x, e (N j x) = N' j (e x)) :
    (⨅ j, LinearMap.ker (N j)).map (e : X →ₗ[R] Y) = ⨅ j, LinearMap.ker (N' j) := by sorry
