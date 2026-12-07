-- Prove2me | Theorems.hex_9a.hex_55.Thm_Kyprianou_Ch10_Grey_actual_population_finite_horizon_survival_limit
-- name    : Kyprianou.Ch10.Grey.actual_population_finite_horizon_survival_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:48:39.706716+00:00
-- url     : https://prove2.me/theorems/9a557468-cc84-5732-9533-fe8e9e2efcd9
-- title:
--   Conditioning the actual population on far-future survival gives its finite-time density
-- statement:
--   Identify survival at each observation from the actual zero hitting time. The original Markov restart and entrance-cumulant semigroup give the survival probabilities; the verified ratio limit gives the size-biased finite-horizon density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (conditional extinction populationDensity)

theorem Kyprianou.Ch10.Grey.actual_population_finite_horizon_survival_limit {Ω : Type} [mΩ : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y) (hY : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (hGrey : GreyAtInfinity T)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x t : Time) (hx : 0 < x) (A : Set Ω) (hA : MeasurableSet[naturalPast Y t] A) :
    Tendsto (fun s : Time => conditional (Y.law x) A {w | (t : Mass)+(s : Mass) < extinction Y w})
      atTop (nhds (∫⁻ w in A, populationDensity Y ρ x t w ∂Y.law x)) := by sorry
