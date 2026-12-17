-- Prove2me | Theorems.hex_a2.hex_60.Thm_MetricWeightSmoothness_GlobalTheory_CompanionTheory_MetWeightSmooth_cInfAt_log_normSq_ratVal
-- name    : MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth.cInfAt_log_normSq_ratVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:05:34.761562+00:00
-- url     : https://prove2.me/theorems/a2603312-15b1-5625-90fe-a53720a6b71f
-- title:
--   Met Weight Smooth: c Inf At log norm Sq rat Val
-- statement:
--   The Met Weight Smooth construction uses the c Inf At log norm Sq rat Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsCInfOfPotential.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsCInfOfPotential.lean#L18-L30

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MetricWeightSmoothness
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
open MetricWeightSmoothness.GlobalTheory MetricWeightSmoothness.GlobalTheory.CompanionTheory MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth

theorem MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth.cInfAt_log_normSq_ratVal {F : Type} [Field F] {σ : F →+* ℂ} {Y : Var F} {g : Y.Fn} {y : Pts Y σ}
    (h : UnitAt (under y) g) : CInfAt (fun z : Pts Y σ => Real.log (‖ratVal g z‖ ^ 2)) y := by sorry
