-- Prove2me | Theorems.hex_4d.hex_90.Thm_MarkovScattering_FiniteReturn_meanVisits_eq
-- name    : MarkovScattering.FiniteReturn.meanVisits_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:18:43.459238+00:00
-- url     : https://prove2.me/theorems/4d903ef2-e367-5e86-8102-6057e52210bc
-- title:
--   Stationary window mass gives finite excursion visits
-- statement:
--   For a finite stochastic chain with nonnegative stationary weights and a root of positive weight accessible from every state, the expected visits to any subset before first positive return equal its stationary weight divided by the root weight. The starting root counts if visible and the return step is excluded.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FiniteReturn.lean#L155-L163

import Definitions.hex_3f.hex_81.Def_MarkovScattering_ExcursionWindow

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem MarkovScattering.FiniteReturn.meanVisits_eq {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hr : 0 < μ r) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r) (B : Finset Ω) :
    meanVisits P r B = (∑ y ∈ B, μ y) / μ r := by sorry
