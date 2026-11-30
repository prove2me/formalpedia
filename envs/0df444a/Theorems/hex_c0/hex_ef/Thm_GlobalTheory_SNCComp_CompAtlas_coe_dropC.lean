-- Prove2me | Theorems.hex_c0.hex_ef.Thm_GlobalTheory_SNCComp_CompAtlas_coe_dropC
-- name    : GlobalTheory.SNCComp.CompAtlas.coe_dropC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:08.483447+00:00
-- url     : https://prove2.me/theorems/c0efa7d3-98a7-553b-aace-fdc9a17d7afc
-- title:
--   Comp Atlas: coe drop C
-- statement:
--   The Comp Atlas construction uses the coe drop C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean#L38-L40

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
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
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical

theorem GlobalTheory.SNCComp.CompAtlas.coe_dropC {n : ℕ} (a : Fin (n + 1)) :
    (dropC a : (Fin (n + 1) → ℂ) → (Fin n → ℂ)) = fun p b => p (a.succAbove b) := by sorry
