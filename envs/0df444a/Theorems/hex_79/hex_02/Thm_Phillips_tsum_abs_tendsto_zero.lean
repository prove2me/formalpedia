-- Prove2me | Theorems.hex_79.hex_02.Thm_Phillips_tsum_abs_tendsto_zero
-- name    : Phillips.tsum_abs_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:52.960157+00:00
-- url     : https://prove2.me/theorems/79020301-7315-5f0e-85ef-e40bea299d4b
-- title:
--   Phillips: tsum abs tendsto zero
-- statement:
--   Lemma 2.2 for real scalars, written with absolute values as in the paper.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L689-L693
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L689-L693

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

theorem Phillips.tsum_abs_tendsto_zero
    (μ : ℕ → (Linfty ℝ →L[ℝ] ℝ))
    (hμ : ∀ a : Linfty ℝ, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k : ℕ, |μ n (e k)|) atTop (𝓝 (0 : ℝ)) := by sorry
