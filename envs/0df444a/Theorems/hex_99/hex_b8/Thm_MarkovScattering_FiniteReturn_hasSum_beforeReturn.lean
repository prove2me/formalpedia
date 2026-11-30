-- Prove2me | Theorems.hex_99.hex_b8.Thm_MarkovScattering_FiniteReturn_hasSum_beforeReturn
-- name    : MarkovScattering.FiniteReturn.hasSum_beforeReturn
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:16:57.341276+00:00
-- url     : https://prove2.me/theorems/99b89f1e-ace3-589c-9098-381255a5b1cb
-- title:
--   Occupation before first return is the stationary mass ratio
-- statement:
--   Let $P$ be a finite stochastic matrix with a nonnegative stationary mass $\mu$. Suppose every state reaches a root $r$ along positive transitions and $\mu(r)>0$. Starting at $r$, sum over times $n\ge 0$ the mass at a state $y$ before any positive return to $r$. The sum is $\mu(y)/\mu(r)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FiniteReturn.lean#L127-L147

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

theorem MarkovScattering.FiniteReturn.hasSum_beforeReturn {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hr : 0 < μ r) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r)
    (y : Ω) : HasSum (fun n => beforeReturn P r n y) (μ y / μ r) := by sorry
