-- Prove2me | Theorems.hex_52.hex_7c.Thm_Phillips_finite_sum_eventually_small
-- name    : Phillips.finite_sum_eventually_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:09.948716+00:00
-- url     : https://prove2.me/theorems/527c4b04-4f1c-5e5e-8143-c6cbeef1de01
-- title:
--   Phillips: finite sum eventually small
-- statement:
--   Eventually, `Σ_{k ∈ s} |μ_n(e_k)| < ε` for *all* finite sets `s` at once.
--   Otherwise one selects late rows `r_j` and pairwise disjoint finite blocks `B_j` with
--   `Σ_{k ∈ B_j} |μ_{r_j}(e_k)| ≥ ε/2`; encoding the blocks (with phases) by one operator `S`,
--   the functionals `ν_j = μ_{r_j} ∘ S` contradict the diagonal statement of Step 1.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L534-L648
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L534-L648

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

theorem Phillips.finite_sum_eventually_small
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ s : Finset ℕ, (∑ k ∈ s, ‖μ n (e k)‖) < ε := by sorry
