-- Prove2me | Theorems.hex_89.hex_a7.Thm_GlobalTheory_SNCRankDrop_insZero_apply
-- name    : GlobalTheory.SNCRankDrop.insZero_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:09.580449+00:00
-- url     : https://prove2.me/theorems/89a7e2a6-92ab-5c3d-8813-b2daa8eca73d
-- title:
--   SNCRank Drop: ins Zero apply
-- statement:
--   The SNCRank Drop construction uses the ins Zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L53-L54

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

theorem GlobalTheory.SNCRankDrop.insZero_apply {n : ℕ} (a : Fin (n + 1)) (z : Fin n → ℂ) :
    insZero a z = Fin.insertNth a 0 z := by sorry
