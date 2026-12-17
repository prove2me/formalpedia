-- Prove2me | Theorems.hex_b3.hex_47.Thm_MetricWeightSmoothness_GlobalTheory_CompanionTheory_MetWeightSmooth_metWeight_isCInf
-- name    : MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth.metWeight_isCInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:31.047778+00:00
-- url     : https://prove2.me/theorems/b347f2ff-ac56-5cdc-9369-f0a7a21292f6
-- title:
--   Met Weight Smooth: met Weight is CInf
-- statement:
--   The Met Weight Smooth construction uses the met Weight is CInf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsCInfOfPotential.lean#L47-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsCInfOfPotential.lean#L47-L77

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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

theorem MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth.metWeight_isCInf : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (Δ : Y.Dv) (m : ∀ σ, C.Met Y σ Δ) (hm : ∀ σ y, PosAt (m σ) y) (Q : ∀ a, LocPot (M.X a)), (∀ a, IsPot (I.pt a) (m (I.ε a)) (Q a) ∧ IsPotential (M.A a) (Q a)) → ∀ σ, (metWeight Δ (m σ) (hm σ)).IsCInf := by sorry
