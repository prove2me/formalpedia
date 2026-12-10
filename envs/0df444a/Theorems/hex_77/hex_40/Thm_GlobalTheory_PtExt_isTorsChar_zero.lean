-- Prove2me | Theorems.hex_77.hex_40.Thm_GlobalTheory_PtExt_isTorsChar_zero
-- name    : GlobalTheory.PtExt.isTorsChar_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:09:02.23993+00:00
-- url     : https://prove2.me/theorems/7740ae7f-6f92-5cf0-8279-c45f30ccb1d9
-- title:
--   Pt Ext: is Tors Char zero
-- statement:
--   The Pt Ext construction uses the is Tors Char zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsCharZero.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsCharZero.lean#L56-L57

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open GlobalTheory.DeRham GlobalTheory.PDiv
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.PtExt.isTorsChar_zero (n : ℕ) : IsTorsChar (A := A) n fun _ _ _ _ ↦ 0 := by sorry
