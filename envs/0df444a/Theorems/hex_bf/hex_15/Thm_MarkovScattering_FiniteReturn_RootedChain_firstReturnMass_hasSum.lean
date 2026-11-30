-- Prove2me | Theorems.hex_bf.hex_15.Thm_MarkovScattering_FiniteReturn_RootedChain_firstReturnMass_hasSum
-- name    : MarkovScattering.FiniteReturn.RootedChain.firstReturnMass_hasSum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:19:27.033913+00:00
-- url     : https://prove2.me/theorems/bf15b47e-7895-5be2-a148-2c29ff85267d
-- title:
--   The finite rooted chain returns almost surely
-- statement:
--   For a rooted finite stochastic chain with positive stationary weights and positive reachability of the root, the distribution of first positive return times has total mass one.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FirstReturn.lean#L55-L68

import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)

theorem MarkovScattering.FiniteReturn.RootedChain.firstReturnMass_hasSum : HasSum (firstReturnMass M.P M.root) 1 := by sorry
