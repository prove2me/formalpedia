-- Prove2me | Theorems.hex_9a.hex_d8.Thm_GlobalTheory_FibPow_smoothOfRelativeDimension_pow
-- name    : GlobalTheory.FibPow.smoothOfRelativeDimension_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:14.404373+00:00
-- url     : https://prove2.me/theorems/9ad81a1c-6ded-5af3-89c7-e14d5d503bd8
-- title:
--   Fib Pow: smooth Of Relative Dimension pow
-- statement:
--   The Fib Pow construction uses the smooth Of Relative Dimension pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmoothOfRelativeDimensionFibrePower.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmoothOfRelativeDimensionFibrePower.lean#L10-L20

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmoothOfRelativeDimensionPowObj
import Definitions.hex_cd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothOfRelativeDimensionFibrePower
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.FibPow

theorem GlobalTheory.FibPow.smoothOfRelativeDimension_pow {X : Scheme.{0}} (A : Over X) (g : ℕ)
    (hA : SmoothOfRelativeDimension g A.hom) (k : ℕ) : SmoothOfRelativeDimension (k * g) (GlobalTheory.KS.pow A k).hom := by sorry
