-- Prove2me | Theorems.hex_c7.hex_e8.Thm_GlobalTheory_TwU_LowGen_ThZA_map
-- name    : GlobalTheory.TwU.LowGen.ThZA_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:09:15.303985+00:00
-- url     : https://prove2.me/theorems/c7e8ba94-2edd-516b-9a36-d7d8b948b0d9
-- title:
--   Low Gen: Th ZA map
-- statement:
--   The Low Gen construction uses the Th ZA map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L62-L70

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_33.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MonomialParamAsLogSeriesStatement
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowCoefficientsOfParameterCoefficientsStatement
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorLowerBoundOfPlaceBoundWitt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LowGen
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TwU.LowGen.ThZA_map (X : Sys p) (K : Type) [Field K] [Algebra (K0 p) K] (j : ℕ)
    (f : MvPowerSeries (X.EA j ⊕ X.EA j) (K0 p)) :
    X.ThZA K j (MvPowerSeries.map (algebraMap (K0 p) K) f) =
      MvPowerSeries.map (algebraMap (K0 p) K) (X.ThZA (K0 p) j f) := by sorry
