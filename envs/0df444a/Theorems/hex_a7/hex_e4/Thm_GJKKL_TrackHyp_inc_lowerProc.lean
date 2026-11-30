-- Prove2me | Theorems.hex_a7.hex_e4.Thm_GJKKL_TrackHyp_inc_lowerProc
-- name    : GJKKL.TrackHyp.inc_lowerProc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:53:40.665896+00:00
-- url     : https://prove2.me/theorems/a7e4d898-5e5d-48c1-a84b-7b00edccbc5f
-- title:
--   Track Hyp: inc lower Proc
-- statement:
--   The Track Hyp construction uses the inc lower Proc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Trajectory/Tracking.lean#L232-L244
-- source:
--   https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Trajectory/Tracking.lean#L232-L244

module
public import Definitions.hex_0f.hex_a3.Def_GJKKL_Trajectory_Increments
public import Definitions.hex_62.hex_6f.Def_GJKKL_History_FirstFailure
public import Definitions.hex_25.hex_76.Def_GJKKL_Greedy_Counting
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking
set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset History Pseudorandom
variable {V : Type*} [Fintype V] [DecidableEq V]
open GJKKL.TrackHyp
variable {H : Finset (Finset V)} {k c : ℕ} {dh δ : ℕ → ℝ} {T : ℕ} {B lam C s : ℝ}
  (hyp : TrackHyp H k c dh δ T B lam C s)
include hyp

theorem GJKKL.TrackHyp.inc_lowerProc {h : List (Finset V)} (hT : h.length < T) (v : V) {a : Finset V}
    (ha : (greedyKernel H).K h a ≠ 0) :
    |lowerProc H dh δ v (a :: h) - lowerProc H dh δ v h| ≤ C := by sorry
