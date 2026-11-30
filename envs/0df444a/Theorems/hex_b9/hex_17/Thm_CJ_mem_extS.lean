-- Prove2me | Theorems.hex_b9.hex_17.Thm_CJ_mem_extS
-- name    : CJ.mem_extS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:59:59.440923+00:00
-- url     : https://prove2.me/theorems/b9176a82-38c4-5c9b-bf23-098d389bae89
-- title:
--   CJ: mem ext S
-- statement:
--   The CJ construction uses the mem ext S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean#L17-L28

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
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]

theorem CJ.mem_extS {ι : Type} [DecidableEq ι] (b : Module.Basis ι K L) (S : Submodule K W) (x : L ⊗[K] W) :
    x ∈ extS L S ↔ ∀ i, equivFinsuppOfBasisLeft b x i ∈ S := by sorry
