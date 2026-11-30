-- Prove2me | Theorems.hex_4d.hex_3b.Thm_GlobalTheory_FlagMeas_layerProd_mul_prod
-- name    : GlobalTheory.FlagMeas.layerProd_mul_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:19:44.936577+00:00
-- url     : https://prove2.me/theorems/4d3bca4c-b057-55d4-821e-98b96e0ebfe8
-- title:
--   Flag Meas: layer Prod mul prod
-- statement:
--   The Flag Meas construction uses the layer Prod mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagLayerProductMeasureMulProdLocal.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagLayerProductMeasureMulProdLocal.lean#L37-L47

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_10.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLayerProductMeasureMulProdLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.layerProd_mul_prod : ∀ (ι : Type) [Fintype ι] (n f a : ℕ) (j : Fin a → ℕ) (s s₁ : Fin a → ℝ)
    (loc : ι → Fin a → ℝ), (∀ i, s i ^ f = s₁ i ^ f * ∏ v, loc v i) →
    layerProd n f j s id = layerProd n f j s₁ id * ∏ v, layerProd n 1 j (loc v) id := by sorry
