-- Prove2me | Theorems.hex_d1.hex_8b.Thm_Kyprianou_Ch10_Draft_result_10_13_pathspace
-- name    : Kyprianou.Ch10.Draft.result_10_13_pathspace
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T17:47:25.876401+00:00
-- url     : https://prove2.me/theorems/d18bb608-d5e4-55c8-96a5-e5da31b35ca7
-- title:
--   Lemma 10.13 on canonical path space (path-space twin of result_10_13)
-- statement:
--   Path-space twin of Lemma 10.13 (Kyprianou, Chapter 10): the survival-conditioned branching population is a continuous-state branching process with immigration (CBI), with the conditioned law realised on canonical path space instead of on the abstract sample space. Under the hypotheses of the original lemma — branching, path-Markov and cadlag properties, an identified branching mechanism $T$ with no killing, and a finite right slope $\rho \ge 0$ at zero — for every initial mass $x>0$ there are: a single probability law $\nu$ on path space $\mathrm{Time}\to\mathrm{Mass}$ whose finite-horizon restrictions are the size-biased laws obtained from the original law by the Doob density $e^{\rho t}Y_t/x$; a reconstructed process $U$; immigration parameters $I$; a CBI candidate $B$ on path space whose state process is $U$ and whose law at initial mass $x$ is $\nu$; and a cumulant $u$; such that the immigration mechanism of $I$ is the size-biased immigration mechanism of $T$ (drift $\sigma^2$ and jump measure reweighted by jump size), it satisfies $\phi_I(\theta) = \psi'(\theta) - \rho$ for $\theta > 0$, and $B$ satisfies the CBI Laplace identity with immigration mechanism $I$ and branching cumulant $u$. No $\mathrm{CandidateLaw}$ on the abstract space $\Omega$ is asserted.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.13; path-space restatement of card result_10_13 (2122e72b), with the immigration triplet built as in Grey.size_biased_immigration_triplet (21581ffa).

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Draft.result_10_13_pathspace :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : Time → Time → Time),
          IsProbabilityMeasure ν ∧
          (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          B.state = (fun (t : Time) (p : Time → Mass) => U p t) ∧
          B.original x = ν ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I u := by
  sorry
