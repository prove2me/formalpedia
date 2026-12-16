-- Prove2me | Theorems.hex_c9.hex_1c.Thm_GlobalTheory_Mum_FibEt_smooth_affineSpace_sp
-- name    : GlobalTheory.Mum.FibEt.smooth_affineSpace_sp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:55:17.04103+00:00
-- url     : https://prove2.me/theorems/c91c8a0b-795b-5420-ad21-7384fe024cfd
-- title:
--   Fib Et: smooth affine Space sp
-- statement:
--   The Fib Et construction uses the smooth affine Space sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateMapEtaleNearProperFibre.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateMapEtaleNearProperFibre.lean#L54-L63

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_99.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNearPointOfEtaleOnFibreSmooth
import Definitions.hex_d2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateMapEtaleNearProperFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.FibEt

theorem GlobalTheory.Mum.FibEt.smooth_affineSpace_sp (R : Type) [CommRing R] (g : ℕ) : Smooth (𝔸(Fin g; Sp R) ↘ Sp R) := by sorry
