-- Prove2me | Theorems.hex_5b.hex_15.Thm_Phillips_full
-- name    : Phillips.full
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:48.47747+00:00
-- url     : https://prove2.me/theorems/5b15622d-6dc2-5ccc-bbab-34b51c26754f
-- title:
--   Phillips: full
-- statement:
--   **Lemma 2.2** (`lem:Phillips`, Phillips' lemma), over `ℝ` or `ℂ`. Let `(μ_n)` be bounded
--   linear functionals on `ℓ^∞(ℕ)` with `μ_n(a) → 0` for every `a ∈ ℓ^∞(ℕ)`. Then, for every
--   `n`, the series `Σ_k |μ_n(e_k)|` converges, `Σ_k |μ_n(e_k)| → 0`, and in particular
--   `μ_n(e_n) → 0`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L675-L686
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L675-L686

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

theorem Phillips.full
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    (∀ n : ℕ, Summable (fun k : ℕ => ‖μ n (e k)‖)) ∧
      Tendsto (fun n => ∑' k : ℕ, ‖μ n (e k)‖) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => μ n (e n)) atTop (𝓝 0) := by sorry
