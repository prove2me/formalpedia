-- Prove2me | Theorems.hex_4a.hex_aa.Thm_GJKKL_Main_Regime_d_split
-- name    : GJKKL.Main.Regime.d_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:46:06.380813+00:00
-- url     : https://prove2.me/theorems/4aaa66cb-3d6c-45b5-b4ea-47dd7e2b1987
-- title:
--   Regime: d split
-- statement:
--   The Regime construction uses the d split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Main/Parameters.lean#L175-L176
-- source:
--   https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Main/Parameters.lean#L175-L176

module
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking
public import Definitions.hex_64.hex_18.Def_GJKKL_Trajectory_Functions
public import Definitions.hex_e4.hex_61.Def_GJKKL_Greedy_VertexCount
public import Definitions.hex_3c.hex_19.Def_GJKKL_Main_Parameters
set_option autoImplicit true
@[expose] public section
public section
open GJKKL GJKKL.Main
open Finset Real Pseudorandom GJKKL.Trajectory
open GJKKL.Main.Regime
variable {k : ℕ} {ε d : ℝ} (R : Regime k ε d)
include R

theorem GJKKL.Main.Regime.d_split : d ^ (1 - ε) * d ^ ε = d := by sorry
