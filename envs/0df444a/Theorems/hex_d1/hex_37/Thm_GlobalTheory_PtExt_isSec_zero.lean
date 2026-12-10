-- Prove2me | Theorems.hex_d1.hex_37.Thm_GlobalTheory_PtExt_isSec_zero
-- name    : GlobalTheory.PtExt.isSec_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:14:13.724811+00:00
-- url     : https://prove2.me/theorems/d1374fb6-b721-565b-9ac9-424d1fc3e102
-- title:
--   Pt Ext: is Sec zero
-- statement:
--   The Pt Ext construction uses the is Sec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsCharZero.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsCharZero.lean#L59-L61

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_VolPoly_isSec_zero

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

theorem GlobalTheory.PtExt.isSec_zero (n : ℕ) {D : Type} [CommRing D] [Algebra R D] (x : Pt A D) :
    IsSec n (fun _ _ _ _ ↦ 0) x fun _ _ _ _ _ ↦ 0 := by sorry
