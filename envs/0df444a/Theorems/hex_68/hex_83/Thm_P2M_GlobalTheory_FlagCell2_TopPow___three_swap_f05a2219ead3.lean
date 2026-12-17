-- Prove2me | Theorems.hex_68.hex_83.Thm_P2M_GlobalTheory_FlagCell2_TopPow___three_swap_f05a2219ead3
-- name    : P2M_GlobalTheory_FlagCell2_TopPow___three_swap_f05a2219ead3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:52:59.663417+00:00
-- url     : https://prove2.me/theorems/6883f0d1-bbe8-5f64-83cb-b7b650ca0fda
-- title:
--   P2 M Global Theory Flag Cell2 Top Pow   three swap f05a2219ead3: P2 M Global Theory Flag Cell2 Top Pow   three swap f05a2219ead3
-- statement:
--   The P2 M Global Theory Flag Cell2 Top Pow   three swap f05a2219ead3 construction uses the P2 M Global Theory Flag Cell2 Top Pow   three swap f05a2219ead3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DzWedgeDzbarSumPowCardEqFactorialDetProd.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DzWedgeDzbarSumPowCardEqFactorialDetProd.lean#L69-L81

import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DzWedgeDzbarSumPowCardEqFactorialDetProd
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
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.TopPow
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem P2M_GlobalTheory_FlagCell2_TopPow___three_swap_f05a2219ead3 {W : Type} [AddCommGroup W] [Module ℂ W] (v w x : W) :
    ExteriorAlgebra.ι ℂ v * (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ x) =
      -(ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v)) := by sorry

alias «GlobalTheory».«FlagCell2».«TopPow».«ι_three_swap» := P2M_GlobalTheory_FlagCell2_TopPow___three_swap_f05a2219ead3
