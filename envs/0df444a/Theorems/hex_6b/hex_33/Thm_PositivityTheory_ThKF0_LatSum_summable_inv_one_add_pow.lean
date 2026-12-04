-- Prove2me | Theorems.hex_6b.hex_33.Thm_PositivityTheory_ThKF0_LatSum_summable_inv_one_add_pow
-- name    : PositivityTheory.ThKF0.LatSum.summable_inv_one_add_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:00.714174+00:00
-- url     : https://prove2.me/theorems/6b3301fa-5598-525e-ab47-ce84069dd32c
-- title:
--   Lat Sum: summable inv one add pow
-- statement:
--   The Lat Sum construction uses the summable inv one add pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/AdelicThetaSumNormLePolynomialScale.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/AdelicThetaSumNormLePolynomialScale.lean#L31-L52

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_05.hex_80.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_AdelicThetaSumNormLePolynomialScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LatSum
open mixedEmbedding

theorem PositivityTheory.ThKF0.LatSum.summable_inv_one_add_pow (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] :
    Summable fun z : latPi F κ =>
      ((1 + ‖(z : κ → mixedSpace F)‖) ^ (Module.finrank ℤ (latPi F κ) + 1))⁻¹ := by sorry
