-- Prove2me | Theorems.hex_ae.hex_44.Thm_MarkovScattering_FiniteReturn_RootedChain_expectedFirstReturn_eq
-- name    : MarkovScattering.FiniteReturn.RootedChain.expectedFirstReturn_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:17:46.657139+00:00
-- url     : https://prove2.me/theorems/ae44aaf4-1b17-5e6c-a0ab-cc9fa467b2bb
-- title:
--   Mean first return equals total stationary mass divided by root mass
-- statement:
--   For a finite stochastic chain $M$ with positive stationary mass $\mu$ and a root $r$ reachable from every state along positive transitions, the expectation of the first positive return time from $r$ is $\bigl(\sum_x\mu(x)\bigr)/\mu(r)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FirstReturn.lean#L100-L122

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel

set_option autoImplicit false

open MarkovScattering
open MarkovScattering.FiniteReturn
open Filter Topology
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)

theorem MarkovScattering.FiniteReturn.RootedChain.expectedFirstReturn_eq :
    expectedFirstReturn M.P M.root = (∑ x, M.mass x) / M.mass M.root := by sorry
