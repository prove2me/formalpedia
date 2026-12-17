-- Prove2me | Theorems.hex_9f.hex_f5.Thm_GlobalTheory_FlatModel_lt_norm_mul_of_close
-- name    : GlobalTheory.FlatModel.lt_norm_mul_of_close
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:48:56.710548+00:00
-- url     : https://prove2.me/theorems/9ff59432-c932-52ec-9389-42ceeee9bc67
-- title:
--   Flat Model: lt norm mul of close
-- statement:
--   The Flat Model construction uses the lt norm mul of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelLevelPPower.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelLevelPPower.lean#L24-L43

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_64.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPowerFrameStatement
import Definitions.hex_e2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapOverInclusionStatement
import Definitions.hex_15.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPairingApproximationStatement
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorApproximationStatement
import Definitions.hex_a3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPower
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.lt_norm_mul_of_close {K : Type} [NormedField K] [IsUltrametricDist K] {a₁ a₂ c₁ c₂ : K} {ε : ℝ}
    (h₂ : ‖a₂‖ ≤ 1) (hc₁ : ‖c₁ - a₁‖ ≤ ε) (hc₂ : ‖c₂ - a₂‖ ≤ ε) (hε1 : ε ≤ 1) (h₁ : ‖a₁‖ ≤ 1)
    (hε : ε < ‖a₁ * a₂‖) : ε < ‖c₁ * c₂‖ := by sorry
