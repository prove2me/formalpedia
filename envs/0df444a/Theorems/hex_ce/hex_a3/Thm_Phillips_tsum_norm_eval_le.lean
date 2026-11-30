-- Prove2me | Theorems.hex_ce.hex_a3.Thm_Phillips_tsum_norm_eval_le
-- name    : Phillips.tsum_norm_eval_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:38.229156+00:00
-- url     : https://prove2.me/theorems/cea38ad2-1d1a-5d60-8342-e9e39815a88d
-- title:
--   Phillips: tsum norm eval le
-- statement:
--   The `ℓ¹` norm of the atomic coefficients is at most the operator norm.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L447-L449
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L447-L449

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]

theorem Phillips.tsum_norm_eval_le (φ : Linfty 𝕜 →L[𝕜] 𝕜) :
    (∑' k : ℕ, ‖φ (e k)‖) ≤ ‖φ‖ := by sorry
