-- Prove2me | Theorems.hex_61.hex_aa.Thm_GlobalTheory_SNCRankDrop_analyticAt_compat
-- name    : GlobalTheory.SNCRankDrop.analyticAt_compat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:09.910293+00:00
-- url     : https://prove2.me/theorems/61aa6f45-a247-5989-98a0-3c1e9113478e
-- title:
--   SNCRank Drop: analytic At compat
-- statement:
--   The SNCRank Drop construction uses the analytic At compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L27-L41

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCRankDrop
open Filter Topology

theorem GlobalTheory.SNCRankDrop.analyticAt_compat {a b : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : FinHolAtlas a X} {B : FinHolAtlas b Y} {μ : Y → X} (hμ : HoloMap B A μ)
    {χ : OpenPartialHomeomorph Y (Fin b → ℂ)} (hχ : IsCompatChart B χ) (k : Fin A.n)
    {z : Fin b → ℂ} (hz : z ∈ χ.target) (hk : μ (χ.symm z) ∈ (A.chart k).source) :
    AnalyticAt ℂ (fun z => A.chart k (μ (χ.symm z))) z := by sorry
