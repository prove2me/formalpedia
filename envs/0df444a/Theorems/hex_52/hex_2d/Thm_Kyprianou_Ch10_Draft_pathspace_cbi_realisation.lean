-- Prove2me | Theorems.hex_52.hex_2d.Thm_Kyprianou_Ch10_Draft_pathspace_cbi_realisation
-- name    : Kyprianou.Ch10.Draft.pathspace_cbi_realisation
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T17:47:15.234206+00:00
-- url     : https://prove2.me/theorems/522d36c3-46b0-57ef-98dc-28d7fc159c98
-- title:
--   Path-space CBI realisation of the conditioned population law
-- statement:
--   The path-space CBI realisation step for Lemma 10.13. Given a CSBP $Y$ with identified branching mechanism $T$ (no killing, finite right slope $\rho\ge 0$), a measurable process $U$ on canonical path space, a family of probability laws $\nu_y$ on path space (one for each initial mass $y>0$) whose finite-horizon restrictions are the size-biased laws obtained from the original law at $y$ by the Doob density $e^{\rho t}Y_t/y$, immigration parameters $I$ whose mechanism is the size-biased immigration mechanism of $T$, and a cumulant $u$ giving the original law's Laplace identity, there exists a CBI candidate $B$ on path space whose state process is $U$, whose law at every initial mass $y>0$ is $\nu_y$, and which satisfies the CBI Laplace identity with immigration mechanism $I$ and branching cumulant $u$. This is the step that packages the conditioned Laplace identity (differentiation of the branching Laplace identity in the Laplace parameter) into a CBI law on path space; it is the path-space analogue of the $\Omega$-space statement Grey.population_conditioned_laplace_on_history, which cannot be used here because it assumes a CandidateLaw on the abstract space.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.13 — the CBI realisation step of the path-space twin result_10_13_pathspace.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Draft.pathspace_cbi_realisation :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ)
      (ν : Time → Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
      (I : Immigration.Parameters) (u : Time → Time → Time),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      (∀ t : Time, Measurable (fun p => U p t)) →
      (∀ (y : Time), 0 < y → IsProbabilityMeasure (ν y) ∧
        ∀ t : Time, (ν y).map (fun p => fun s : Iic t => U p s) =
          ((Y.law y).withDensity (populationDensity Y ρ y t)).map
            (fun w => fun s : Iic t => Y.process s.1 w)) →
      (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) →
      (∀ (y t θ : Time), laplace Y y t θ = expNegMass (u t θ) (y : Mass)) →
      ∃ B : Immigration.CBIRaw (Time → Mass),
        B.state = (fun (t : Time) (p : Time → Mass) => U p t) ∧
        (∀ (y : Time), 0 < y → B.original y = ν y) ∧
        Immigration.HasCBILaplace B I u := by
  sorry
