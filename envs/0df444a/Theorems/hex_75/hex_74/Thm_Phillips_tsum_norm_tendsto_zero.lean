-- Prove2me | Theorems.hex_75.hex_74.Thm_Phillips_tsum_norm_tendsto_zero
-- name    : Phillips.tsum_norm_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:03:09.281135+00:00
-- url     : https://prove2.me/theorems/75746260-fb21-51ae-8e88-c4baa1c11e56
-- title:
--   Phillips: tsum norm tendsto zero
-- statement:
--   Main conclusion of Lemma 2.2: `Σ_k |μ_n(e_k)| → 0` (each series converges by
--   `summable_norm_eval`).
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L654-L669
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L654-L669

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

theorem Phillips.tsum_norm_tendsto_zero
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k : ℕ, ‖μ n (e k)‖) atTop (𝓝 (0 : ℝ)) := by sorry
