-- Prove2me | Theorems.hex_8f.hex_11.Thm_Formalism_L2_Th1_Top_ThetaHomothety_opU_scale
-- name    : Formalism.L2.Th1.Top.ThetaHomothety.opU_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:52:18.173267+00:00
-- url     : https://prove2.me/theorems/8f11fcc5-2bb9-508c-98b9-82d852af4f28
-- title:
--   Theta Homothety: op U scale
-- statement:
--   The Theta Homothety construction uses the op U scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThetaAdditiveHomogeneousHomothety.lean#L111-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThetaAdditiveHomogeneousHomothety.lean#L111-L118

import Definitions.hex_90.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementM
import Definitions.hex_d9.hex_e2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormTwelveCubedEqOneOfFiveLePrime
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Theorems.hex_b2.hex_fa.Thm_Formalism_L2_Th1_F_Homog_opU_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy jInv)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.Top.ThetaHomothety
open Formalism.L2.Th1.F (scalePair opU herm th0 area taylor0 sgStar)

theorem Formalism.L2.Th1.Top.ThetaHomothety.opU_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (ω₀ s z : ℂ) :
    opU (scalePair L c hc) (c * s) (th0 (scalePair L c hc) (c * ω₀ / 2)) (c * z) =
      opU L s (th0 L (ω₀ / 2)) z := by sorry
