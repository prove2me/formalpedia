-- Prove2me | Theorems.hex_8e.hex_fa.Thm_GlobalTheory_FlagCell2_isOpen_setOf_mem_frames
-- name    : GlobalTheory.FlagCell2.isOpen_setOf_mem_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:27:30.457949+00:00
-- url     : https://prove2.me/theorems/8efaae4e-e116-5507-aefb-a83416fee6d1
-- title:
--   Flag Cell2: is Open set Of mem frames
-- statement:
--   The Flag Cell2 construction uses the is Open set Of mem frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenFlagBundleCellAndCoordsRegular.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenFlagBundleCellAndCoordsRegular.lean#L15-L30

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_f8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFlagBundleCellAndCoordsRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.FlagCell2

theorem GlobalTheory.FlagCell2.isOpen_setOf_mem_frames {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] [Finite ι] {m k : ι → ℕ}
    {M : GlobalTheory.ZH.RatModel F Ω} (S : Fr M m k) (B : Mat m Ω) : IsOpen {z : M.Z | B ∈ S.S z} := by sorry
