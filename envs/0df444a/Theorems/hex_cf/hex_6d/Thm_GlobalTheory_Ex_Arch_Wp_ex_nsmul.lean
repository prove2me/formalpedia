-- Prove2me | Theorems.hex_cf.hex_6d.Thm_GlobalTheory_Ex_Arch_Wp_ex_nsmul
-- name    : GlobalTheory.Ex.Arch.Wp.ex_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:17:54.312056+00:00
-- url     : https://prove2.me/theorems/cf6dcf74-ff68-5845-8918-507e85e8e594
-- title:
--   Wp: ex nsmul
-- statement:
--   The Wp construction uses the ex nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/CubNFrame.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/CubNFrame.lean#L14-L19

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_78.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch GlobalTheory.Ex.Arch.Wp
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}

theorem GlobalTheory.Ex.Arch.Wp.ex_nsmul (d : Dict N B) (i : ℕ) (z : Fin B.gB → ℂ) : d.ex (i • z) = d.ex z ^ i := by sorry
