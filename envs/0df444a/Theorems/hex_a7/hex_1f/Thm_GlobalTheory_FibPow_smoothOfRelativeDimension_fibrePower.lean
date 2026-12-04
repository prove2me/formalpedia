-- Prove2me | Theorems.hex_a7.hex_1f.Thm_GlobalTheory_FibPow_smoothOfRelativeDimension_fibrePower
-- name    : GlobalTheory.FibPow.smoothOfRelativeDimension_fibrePower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:45:05.165426+00:00
-- url     : https://prove2.me/theorems/a71fcca6-8ee5-5009-a72c-976c45623f79
-- title:
--   Fib Pow: smooth Of Relative Dimension fibre Power
-- statement:
--   The Fib Pow construction uses the smooth Of Relative Dimension fibre Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmoothOfRelativeDimensionFibrePower.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmoothOfRelativeDimensionFibrePower.lean#L22-L28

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

theorem GlobalTheory.FibPow.smoothOfRelativeDimension_fibrePower : ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (s : X ⟶ Sp R) (d g : ℕ),
    SmoothOfRelativeDimension d s → ∀ (A : Over X) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → ∀ k : ℕ, SmoothOfRelativeDimension (d + k * g) ((GlobalTheory.KS.pow A k).hom ≫ s) := by sorry
