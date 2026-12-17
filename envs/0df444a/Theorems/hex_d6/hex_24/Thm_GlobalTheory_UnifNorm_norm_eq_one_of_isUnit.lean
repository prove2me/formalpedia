-- Prove2me | Theorems.hex_d6.hex_24.Thm_GlobalTheory_UnifNorm_norm_eq_one_of_isUnit
-- name    : GlobalTheory.UnifNorm.norm_eq_one_of_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:16:14.104189+00:00
-- url     : https://prove2.me/theorems/d624df76-5f99-5abd-8cf3-ba37dff1bb6a
-- title:
--   Unif Norm: norm eq one of is Unit
-- statement:
--   The Unif Norm construction uses the norm eq one of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUniformizerConstant.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUniformizerConstant.lean#L29-L39

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUniformizerConstant
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_6d.hex_d7.Thm_GlobalTheory_Ex_GoodTrait_norm_eq_one_of_isUnit
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_5c.hex_49.Thm_GlobalTheory_TestValuation_norm_eq_one_of_isUnit
import Theorems.hex_ed.hex_5a.Thm_GlobalTheory_ZH_IntegralSum_norm_eq_one_of_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.UnifNorm

theorem GlobalTheory.UnifNorm.norm_eq_one_of_isUnit (p : ℕ) [Fact p.Prime] {x : 𝓞_ℂ_[p]} (hx : IsUnit x) :
    ‖(x : ℂ_[p])‖ = 1 := by sorry
