-- Prove2me | Theorems.hex_a5.hex_55.Thm_GlobalTheory_GoodTop_Piola_dbar_finset_prod
-- name    : GlobalTheory.GoodTop.Piola.dbar_finset_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:55:01.386817+00:00
-- url     : https://prove2.me/theorems/a55511a9-5425-5bbd-ba85-bd0233dfa154
-- title:
--   Piola: dbar finset prod
-- statement:
--   The Piola construction uses the dbar finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityWirtingerAntiholomorphic.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityWirtingerAntiholomorphic.lean#L36-L43

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_03.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityWirtingerAntiholomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
noncomputable section
open GlobalTheory GlobalTheory.GoodTop GlobalTheory.GoodTop.Piola
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.GoodTop.Piola.dbar_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {g : ι → E → ℂ} {z : E}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) (u : E) :
    dbar (fun x => ∏ i ∈ s, g i x) z u = ∑ k ∈ s, dbar (g k) z u * ∏ i ∈ s.erase k, g i z := by sorry
