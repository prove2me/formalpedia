-- Prove2me | Theorems.hex_5a.hex_3e.Thm_Phillips_uniform
-- name    : Phillips.uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:15.986699+00:00
-- url     : https://prove2.me/theorems/5a3ec8bc-3065-5d53-a57b-da17d7e35f55
-- title:
--   Phillips: uniform
-- statement:
--   **Lemma 2.3** (`lem:cor-Phillips`). Let `S : ℓ^∞ → X` be a bounded operator and
--   `t n ≥ 0` with `t n → 0`. Then `‖(T (t n) - Id) (S (e n))‖ → 0`.
--
--   Only strong right-continuity of `T` at zero is required; the semigroup law and
--   completeness of `X` are not used.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L752-L782
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L752-L782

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
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem Phillips.uniform
    (S : Linfty 𝕜 →L[𝕜] X)
    (T : ℝ → (X →L[𝕜] X))
    (hT : ∀ x : X,
      Tendsto (fun s : ℝ => T s x)
        (nhdsWithin 0 (Set.Ici 0)) (𝓝 x))
    (t : ℕ → ℝ)
    (ht_nonneg : ∀ n : ℕ, 0 ≤ t n)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto
      (fun n =>
        ‖(T (t n) - ContinuousLinearMap.id 𝕜 X) (S (e n))‖)
      atTop (𝓝 0) := by sorry
