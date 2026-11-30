-- Prove2me | Theorems.hex_55.hex_72.Thm_MarkovScattering_FiniteReturn_tendsto_killed_stationary
-- name    : MarkovScattering.FiniteReturn.tendsto_killed_stationary
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:15:00.414948+00:00
-- url     : https://prove2.me/theorems/55725f5c-6bee-5b0d-9197-d4c765c88976
-- title:
--   Killed stationary mass tends to zero when the root is reachable
-- statement:
--   Let $P$ be a nonnegative stochastic matrix on a finite state space $\Omega$, let $\mu$ be a nonnegative stationary mass, and let $r$ be a state reachable from every state along positive transitions. Starting at $\mu$ and deleting all mass arriving at $r$ at each step, the remaining mass at each state $y$ tends to zero.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FiniteReturn.lean#L69-L109

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn

set_option autoImplicit false

open MarkovScattering
open MarkovScattering.FiniteReturn
open Filter Topology
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
noncomputable section

theorem MarkovScattering.FiniteReturn.tendsto_killed_stationary {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r)
    (y : Ω) : Tendsto (fun n => evolve P r μ n y) atTop (𝓝 0) := by sorry
