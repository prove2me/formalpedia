-- Prove2me | Theorems.hex_85.hex_e9.Thm_GlobalTheory_WeightedCount_weighted_count
-- name    : GlobalTheory.WeightedCount.weighted_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:51:19.236933+00:00
-- url     : https://prove2.me/theorems/85e9faec-4e43-5210-a259-d731e6ee70e2
-- title:
--   Weighted Count: weighted count
-- statement:
--   The Weighted Count construction uses the weighted count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralTupleLatticeCountBound.lean#L15-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralTupleLatticeCountBound.lean#L15-L129

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_cb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SiegelConeIntegralMatrixLatticeCount
import Definitions.hex_9d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumPiProdEnnreal
import Definitions.hex_38.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralTupleLatticeCountBound
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeightedCount
open NumberField GlobalTheory.LatCount

theorem GlobalTheory.WeightedCount.weighted_count : ∀ (D : D7) (κ : Type) [Fintype κ] (L : ℕ), 0 < L → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ s : κ → ℝ, (∀ k, 0 < s k) → ∑' η : κ → D.host.E,
      {η : κ → D.host.E | ∀ k, IsIntegral ℤ ((L : D.host.E) * η k)}.indicator
        (fun η => ENNReal.ofReal (((1 + ∑ k, (∑ τ, ‖tauE D τ (η k)‖) / s k) ^ N)⁻¹)) η ≤
      ENNReal.ofReal (C * ∏ k, max 1 (s k) ^ Module.finrank ℚ D.host.E) := by sorry
