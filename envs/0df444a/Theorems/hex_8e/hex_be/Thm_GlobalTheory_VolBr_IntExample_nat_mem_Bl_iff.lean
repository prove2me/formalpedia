-- Prove2me | Theorems.hex_8e.hex_be.Thm_GlobalTheory_VolBr_IntExample_nat_mem_Bl_iff
-- name    : GlobalTheory.VolBr.IntExample.nat_mem_Bl_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:18:20.093492+00:00
-- url     : https://prove2.me/theorems/8ebe7d1b-d958-5a7c-b169-27e5f997479f
-- title:
--   Int Example: nat mem Bl iff
-- statement:
--   The Int Example construction uses the nat mem Bl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CharZeroFunctionField.lean#L174-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CharZeroFunctionField.lean#L174-L190

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory GlobalTheory.VolBr
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
open GlobalTheory.VolBr.IntExample
open GlobalTheory.Points GlobalTheory.CechPic

theorem GlobalTheory.VolBr.IntExample.nat_mem_Bl_iff (a : ℤ) (n : ℕ) : (n : (Sp ℤ).functionField) ∈ pair.Bl a 1 1 ↔ n ≤ 3 := by sorry
