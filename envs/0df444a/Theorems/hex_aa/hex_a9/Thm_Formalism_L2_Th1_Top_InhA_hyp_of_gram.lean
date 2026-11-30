-- Prove2me | Theorems.hex_aa.hex_a9.Thm_Formalism_L2_Th1_Top_InhA_hyp_of_gram
-- name    : Formalism.L2.Th1.Top.InhA.hyp_of_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:07.481288+00:00
-- url     : https://prove2.me/theorems/aaa9d576-afc0-567f-852c-00fc436231fc
-- title:
--   Inh A: hyp of gram
-- statement:
--   The Inh A construction uses the hyp of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/RenameBlockSingleVariableSeries.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/RenameBlockSingleVariableSeries.lean#L17-L39

import Definitions.hex_e1.hex_4b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementB
import Definitions.hex_63.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelCondition
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.InhA
open Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)

theorem Formalism.L2.Th1.Top.InhA.hyp_of_gram (l : ℕ) [Fact l.Prime] (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hU : UnrOK (MaximalUnramifiedExtension l) l σ)
    (hζ : ∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ 2 - 1)) (E : Type) [Fintype E] [DecidableEq E] :
    ∃ f f' : E → (Bool × E) → MaximalUnramifiedExtension l, IsHypPair σ f f' := by sorry
