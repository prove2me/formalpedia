-- Prove2me | Theorems.hex_8e.hex_80.Thm_GlobalTheory_FlatModel_norm_quot_sub_lt
-- name    : GlobalTheory.FlatModel.norm_quot_sub_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:43:48.116007+00:00
-- url     : https://prove2.me/theorems/8e809ae8-cacf-52fa-8517-2e0ec7a133bf
-- title:
--   Flat Model: norm quot sub lt
-- statement:
--   The Flat Model construction uses the norm quot sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelLevelPPowerTangent.lean#L39-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelLevelPPowerTangent.lean#L39-L81

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_6d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicComparisonStatement
import Definitions.hex_88.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointFrameMapStatement
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointCompleteFieldStatement
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicOverInclusionStatement
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPowerTangent
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.norm_quot_sub_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (x y : 𝓞_ℂ_[p]) (A B κ q : ℂ_[p])
    (hbig : (p : ℝ)⁻¹ ^ n < ‖((x * y : 𝓞_ℂ_[p]) : ℂ_[p])‖)
    (hA : ‖(x : ℂ_[p]) - A‖ ≤ (p : ℝ)⁻¹ ^ n) (hB : ‖(y : ℂ_[p]) - B‖ ≤ (p : ℝ)⁻¹ ^ n)
    (hq : q * A = κ * B) (hκ : κ ≠ 0) :
    ‖q * (x : ℂ_[p]) / (y : ℂ_[p]) - κ‖ < ‖κ‖ := by sorry
