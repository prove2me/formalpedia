-- Prove2me | Theorems.hex_8c.hex_03.Thm_GlobalTheory_TwU_LowGen_cofactor_lower_bound_of_place_bound_witt
-- name    : GlobalTheory.TwU.LowGen.cofactor_lower_bound_of_place_bound_witt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:09:17.490265+00:00
-- url     : https://prove2.me/theorems/8c035cd9-24ca-567d-80aa-bf44cd5102d5
-- title:
--   Low Gen: cofactor lower bound of place bound witt
-- statement:
--   The Low Gen construction uses the cofactor lower bound of place bound witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L92-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L92-L138

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_33.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MonomialParamAsLogSeriesStatement
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowCoefficientsOfParameterCoefficientsStatement
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorLowerBoundOfPlaceBoundWitt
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

theorem GlobalTheory.TwU.LowGen.cofactor_lower_bound_of_place_bound_witt : ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (Y : Pend X) (j : ℕ) (v : X.Pl) (g : ℝ),
    MvPowerSeries.constantCoeff Y.be = 0 → IsPlaceCofactorValuationLowerBound X Y.be j v g → Y.LowAt j v g := by sorry
