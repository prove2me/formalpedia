-- Prove2me | Theorems.hex_d0.hex_8e.Thm_GlobalTheory_ChernConj_cHess_comp_conjV
-- name    : GlobalTheory.ChernConj.cHess_comp_conjV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:53:10.765363+00:00
-- url     : https://prove2.me/theorems/d08ef0ec-08b2-59f4-8d1f-2ccd4733f64e
-- title:
--   Chern Conj: c Hess comp conj V
-- statement:
--   The Chern Conj construction uses the c Hess comp conj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntInvariantUnderConjugation.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntInvariantUnderConjugation.lean#L22-L35

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
import Definitions.hex_fc.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugation
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.ConjChart GlobalTheory.ShFam
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb)
open scoped ENNReal
open GlobalTheory GlobalTheory.ChernConj

theorem GlobalTheory.ChernConj.cHess_comp_conjV (n : ℕ) (g : V n → ℝ) (y : V n) :
    cHess n ((fun v => (g v : ℂ)) ∘ conjV n) y =
      (cHess n (fun v => (g v : ℂ)) (conjV n y)).map (starRingEnd ℂ) := by sorry
