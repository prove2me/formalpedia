-- Prove2me | Theorems.hex_60.hex_65.Thm_GlobalTheory_TwU_LowGen_map_coordZA
-- name    : GlobalTheory.TwU.LowGen.map_coordZA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:09:41.037683+00:00
-- url     : https://prove2.me/theorems/60653e4e-56df-5a6c-b56a-8f254bb9e1e8
-- title:
--   Low Gen: map coord ZA
-- statement:
--   The Low Gen construction uses the map coord ZA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L58-L60

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_33.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MonomialParamAsLogSeriesStatement
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowCoefficientsOfParameterCoefficientsStatement
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorLowerBoundOfPlaceBoundWitt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_41.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_coordZA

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

theorem GlobalTheory.TwU.LowGen.map_coordZA (X : Sys p) (K : Type) [Field K] [Algebra (K0 p) K] (j : ℕ) (s : X.EA j ⊕ X.EA j) :
    MvPowerSeries.map (algebraMap (K0 p) K) (X.coordZA (K0 p) j s) = X.coordZA K j s := by sorry
