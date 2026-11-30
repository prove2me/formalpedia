-- Prove2me | Theorems.hex_7b.hex_03.Thm_GJKKL_Main_Regime_dhat_le_dx
-- name    : GJKKL.Main.Regime.dhat_le_dx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:46:46.686541+00:00
-- url     : https://prove2.me/theorems/7b037653-6e9e-4dc6-8c11-9adabd40491b
-- title:
--   Regime: dhat le dx
-- statement:
--   The Regime construction uses the dhat le dx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Main/TrackParams.lean#L89-L93
-- source:
--   https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Main/TrackParams.lean#L89-L93

module
public import Definitions.hex_3c.hex_19.Def_GJKKL_Main_Parameters
public import Definitions.hex_8e.hex_4a.Def_GJKKL_Main_TrackParams
set_option autoImplicit true
@[expose] public section
public section
open GJKKL GJKKL.Main
open Finset Real Pseudorandom GJKKL.Trajectory
open GJKKL.Main.Regime
variable {k : ℕ} {ε d : ℝ} (R : Regime k ε d)
include R
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
variable {a : ℝ} {m : ℕ} (ha : 0 < a) (hm : (m : ℝ) ≤ (1 - d ^ (-(ε ^ 3))) * a)
include ha hm

theorem GJKKL.Main.Regime.dhat_le_dx {t : ℕ} (ht : t ≤ m) : dhat k d a t ≤ d * pfrac a t := by sorry
