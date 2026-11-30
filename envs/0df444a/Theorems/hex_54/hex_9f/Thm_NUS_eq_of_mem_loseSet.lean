-- Prove2me | Theorems.hex_54.hex_9f.Thm_NUS_eq_of_mem_loseSet
-- name    : NUS.eq_of_mem_loseSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:49:20.311993+00:00
-- url     : https://prove2.me/theorems/549f3a5a-e282-52b8-849c-204739a35240
-- title:
--   NUS: eq of mem lose Set
-- statement:
--   If `v` loses coverage when `u` is switched off, then `u` is the unique activated
--   distinguished element covering `v`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L773-L779
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L773-L779

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.eq_of_mem_loseSet {R : Finset (Configuration V)} {σ ω : V → Bool} {u v w : V}
    (hv : v ∈ loseSet R σ ω u) (hw : w ∈ covSet R v) (hww : ω w = true) : w = u := by sorry
