-- Prove2me | Theorems.hex_a4.hex_c0.Thm_GlobalTheory_HTLat_bijective_pairT_of_lev
-- name    : GlobalTheory.HTLat.bijective_pairT_of_lev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:36:52.506728+00:00
-- url     : https://prove2.me/theorems/a4c070ac-469e-5c6a-8e20-cf6f5826421b
-- title:
--   HTLat: bijective pair T of lev
-- statement:
--   The HTLat construction uses the bijective pair T of lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectivePairTOfLev.lean#L77-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectivePairTOfLev.lean#L77-L95

import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_37.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectivePairTOfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat

theorem GlobalTheory.HTLat.bijective_pairT_of_lev : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C)) (ε : Eps p C), (∀ (n : ℕ) (x : GlobalTheory.ChTor.Pts A.A), x ^ p ^ n = 1 → ∃ t : TateA A p, t.lev n = x) → (∀ (n : ℕ) (t : TateA A p), t.lev n = 1 ↔ ∃ s : TateA A p, t = (p : ℤ_[p]) ^ n • s) → Function.Bijective (pairT A ε).flip ∧ Function.Bijective (pairT A ε) := by sorry
