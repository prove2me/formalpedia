-- Prove2me | Theorems.hex_5c.hex_60.Thm_Formalism_MainNotions_G_Joints_F2_padic_log_unit_factor_series
-- name    : Formalism.MainNotions.G.Joints.F2.padic_log_unit_factor_series
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:45:10.143716+00:00
-- url     : https://prove2.me/theorems/5c60bf4e-e2b7-5d72-86b9-7caa6dbb55b1
-- title:
--   F2: padic log unit factor series
-- statement:
--   The F2 construction uses the padic log unit factor series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/InitialMinorTransposeMemHighestWeight.lean#L575-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/InitialMinorTransposeMemHighestWeight.lean#L575-L599

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F2
open Formalism.MainNotions.G Formalism.MainNotions.tableLineDegreeFive Finset

theorem Formalism.MainNotions.G.Joints.F2.padic_log_unit_factor_series (p : ℕ) [hp : Fact p.Prime]
    (hprod : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℚ_[p]), (∀ i ∈ s, ‖f i - 1‖ < 1) →
      plog p (∏ i ∈ s, f i) = ∑ i ∈ s, plog p (f i))
    (t : ℕ) (n : ℕ) :
    plog p (cUnit (p ^ (t + 1)) n : ℚ_[p]) =
      ∑' s : ℕ, (((-1 : ℚ) ^ s * ((p ^ (t + 1) : ℕ) : ℚ) ^ (s + 1) * harm (p ^ (t + 1)) (s + 1) / ((s : ℚ) + 1) *
        powSum (s + 1) n : ℚ) : ℚ_[p]) := by sorry
