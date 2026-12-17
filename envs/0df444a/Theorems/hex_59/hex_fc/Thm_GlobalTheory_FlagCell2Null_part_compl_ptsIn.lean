-- Prove2me | Theorems.hex_59.hex_fc.Thm_GlobalTheory_FlagCell2Null_part_compl_ptsIn
-- name    : GlobalTheory.FlagCell2Null.part_compl_ptsIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:29:46.279881+00:00
-- url     : https://prove2.me/theorems/59fc77fc-84fc-5e83-910b-418d2fb93aa9
-- title:
--   Flag Cell2 Null: part compl pts In
-- statement:
--   The Flag Cell2 Null construction uses the part compl pts In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartComplComplexPointsInOpenEqZero.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartComplComplexPointsInOpenEqZero.lean#L18-L22

import Mathlib
import Definitions.hex_79.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeImageComplPtsIn
import Definitions.hex_1d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarChartMeasureTransfer
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_be.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartComplComplexPointsInOpenEqZero
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell2Null

theorem GlobalTheory.FlagCell2Null.part_compl_ptsIn : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (Y : Var F) (β : (atlas Y σ).Fld) (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ s : ℤˣ, (atlas Y σ).part β s (ptsIn Y.str σ W)ᶜ = 0 := by sorry
