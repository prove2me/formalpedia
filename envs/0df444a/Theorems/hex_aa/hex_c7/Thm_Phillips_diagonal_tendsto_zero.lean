-- Prove2me | Theorems.hex_aa.hex_c7.Thm_Phillips_diagonal_tendsto_zero
-- name    : Phillips.diagonal_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:31.47885+00:00
-- url     : https://prove2.me/theorems/aac7754a-fe04-46be-9a35-e0fc56519adc
-- title:
--   Phillips: diagonal tendsto zero
-- statement:
--   Step 1 (diagonal statement): if `μ_n(a) → 0` for every `a ∈ ℓ^∞`, then
--   `μ_n(e_n) → 0`. This is the "in particular" part of Lemma 2.2, proved first; the full
--   lemma (`Phillips.full`) is deduced from it.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L341-L345
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L341-L345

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
attribute [local instance] Classical.propDecidable
variable {𝕜 : Type*} [RCLike 𝕜]

theorem Phillips.diagonal_tendsto_zero
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    Tendsto (fun n => μ n (e n)) atTop (𝓝 0) := by sorry
