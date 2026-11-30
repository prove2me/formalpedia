-- Prove2me | Theorems.hex_a6.hex_31.Thm_MarkovScattering_FiniteReturn_RootedChain_trace_meanVisits
-- name    : MarkovScattering.FiniteReturn.RootedChain.trace_meanVisits
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:19:31.473476+00:00
-- url     : https://prove2.me/theorems/a6311abb-516f-56c7-a7b8-5f5495aff6bd
-- title:
--   Visits in the finite first-hit trace
-- statement:
--   For a rooted finite stochastic chain, restrict by first hitting a visible window containing the root. The expected number of visible states visited before positive root return, including the starting root, equals stationary window mass divided by root mass.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/TraceKernel.lean#L221-L226

import Definitions.hex_3f.hex_81.Def_MarkovScattering_ExcursionWindow
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)
variable (B : Finset Ω)

theorem MarkovScattering.FiniteReturn.RootedChain.trace_meanVisits (hr : M.root ∈ B) :
    meanVisits (M.traceKernel B) ⟨M.root, hr⟩ Finset.univ = (∑ b ∈ B, M.mass b) / M.mass M.root := by sorry
