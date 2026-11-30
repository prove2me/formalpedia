-- Prove2me | Theorems.hex_d2.hex_5d.Thm_Formalism_L2_Th1_Top_ThetaHomothety_coeff_single_variable_series
-- name    : Formalism.L2.Th1.Top.ThetaHomothety.coeff_single_variable_series
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:51:56.786911+00:00
-- url     : https://prove2.me/theorems/d25d2aba-5899-548e-8acd-037d429ff1ac
-- title:
--   Theta Homothety: coeff single variable series
-- statement:
--   The Theta Homothety construction uses the coeff single variable series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThetaAdditiveHomogeneousHomothety.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThetaAdditiveHomogeneousHomothety.lean#L73-L80

import Definitions.hex_90.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementM
import Definitions.hex_d9.hex_e2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormTwelveCubedEqOneOfFiveLePrime
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Theorems.hex_35.hex_1b.Thm_Formalism_InvariantFactorPaths_G7_coeff_single_variable_series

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
open Classical

theorem Formalism.L2.Th1.Top.ThetaHomothety.coeff_single_variable_series {K n : Type} [Field K] (i : n) (f : PowerSeries K) (e : n →₀ ℕ) :
    MvPowerSeries.coeff e (at1 i f) =
      if e = Finsupp.single i (e i) then PowerSeries.coeff (e i) f else 0 := by sorry
