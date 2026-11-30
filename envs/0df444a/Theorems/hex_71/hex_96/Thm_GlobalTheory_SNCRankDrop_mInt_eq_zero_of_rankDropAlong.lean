-- Prove2me | Theorems.hex_71.hex_96.Thm_GlobalTheory_SNCRankDrop_mInt_eq_zero_of_rankDropAlong
-- name    : GlobalTheory.SNCRankDrop.mInt_eq_zero_of_rankDropAlong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:12.7636+00:00
-- url     : https://prove2.me/theorems/7196129c-24f8-5bcd-a533-e36381c134ef
-- title:
--   SNCRank Drop: m Int eq zero of rank Drop Along
-- statement:
--   The SNCRank Drop construction uses the m Int eq zero of rank Drop Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L67-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L67-L119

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

theorem GlobalTheory.SNCRankDrop.mInt_eq_zero_of_rankDropAlong : ∀ (d n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas d X)
    (B : FinHolAtlas (n + 1) Y) (μ : Y → X) (hμ : HoloMap B A μ) (q r : ℕ) (L : Fin q → LocPot X)
    (t : Fin q → X → X → ℂ) (W : Fin r → Set Y) (e : Fin q → Fin r → ℕ) (k : Fin r)
    (C : FinHolAtlas n (W k)), HoloMap C B Subtype.val → GlobalTheory.SNCComp.IsSNCAtlas B μ L t W e k C →
    RankDropAlong A μ B (W k) → ∀ Φ : Fin n → LocPot X, (∀ i, IsPotential A (Φ i)) →
    ∀ g : W k → ℝ, mInt C (fun i => ((Φ i).pullback μ hμ.1).pullback Subtype.val continuous_subtype_val) g = 0 := by sorry
