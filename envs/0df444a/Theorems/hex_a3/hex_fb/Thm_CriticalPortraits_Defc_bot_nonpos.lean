-- Prove2me | Theorems.hex_a3.hex_fb.Thm_CriticalPortraits_Defc_bot_nonpos
-- name    : CriticalPortraits.Defc_bot_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:30:52.197823+00:00
-- url     : https://prove2.me/theorems/a3fbe24f-2a12-46ac-936c-156e2f153bd2
-- title:
--   Critical Portraits: Defc bot nonpos
-- statement:
--   **E2 (lower boundary).** `D(0) ≤ 0` from canonicity.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Surjectivity.lean#L172-L180
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Surjectivity.lean#L172-L180

module
public import Definitions.hex_a4.hex_7e.Def_LeanPool_CriticalPortraits_Injectivity
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_4b.hex_c7.Def_LeanPool_CriticalPortraits_Surjectivity
set_option autoImplicit true
@[expose] public section
public section
open CriticalPortraits
open Finset
open scoped BigOperators

theorem CriticalPortraits.Defc_bot_nonpos {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {U : Finset (ZMod (d * m))} (hcanon : LevelCanonical d m U)
    {u : ZMod (d * m)} (hu : u ∈ U) (hlu : 1 ≤ u.val / m) :
    Defc U (u.val % m) (u.val / m) u.val 0 ≤ 0 := by sorry
