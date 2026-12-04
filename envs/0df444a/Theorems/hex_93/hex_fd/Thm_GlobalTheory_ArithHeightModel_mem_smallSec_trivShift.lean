-- Prove2me | Theorems.hex_93.hex_fd.Thm_GlobalTheory_ArithHeightModel_mem_smallSec_trivShift
-- name    : GlobalTheory.ArithHeightModel.mem_smallSec_trivShift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:32:32.080335+00:00
-- url     : https://prove2.me/theorems/93fd23b5-c812-56ee-b6bb-8600fd48edec
-- title:
--   Arith Height Model: mem small Sec triv Shift
-- statement:
--   The Arith Height Model construction uses the mem small Sec triv Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSmallSecTrivShift.lean#L252-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSmallSecTrivShift.lean#L252-L258

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb bas)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ArithHeightModel
variable {k : Type} [CommRing k] {σ : k →+* ℂ} {D : ℕ}

theorem GlobalTheory.ArithHeightModel.mem_smallSec_trivShift (t : ℝ) (s : (trivShift k t).B.Sec) :
    s ∈ (trivShift k t).smallSec ↔
      ∀ σ (y : CxPts (𝟙 (Sp k)) σ), ‖ev _ σ ⊤ (s.f PUnit.unit) y‖ ≤ Real.exp t := by sorry
