-- Prove2me | Theorems.hex_a4.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_13_v3
-- name    : Kyprianou.Ch10.Draft.result_10_13_v3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:45:31.081421+00:00
-- url     : https://prove2.me/theorems/a42e5ebe-6e8c-551d-a288-09791cefed11
-- title:
--   Lemma 10.13 over the Round-21 tilted family (v3)
-- statement:
--   Lemma 10.13 (Kyprianou, Chapter 10) re-pointed onto the Round-21 tilted family (Definition 195715db). Under the hypotheses of the published card result_10_13 (2122e72b) — branching, path-Markov and cadlag properties, an identified branching mechanism T with no killing, and a finite right slope rho >= 0 — for every initial mass x > 0 and every tilted family Fam : Round21.TiltedFamily Y rho x (Definition 195715db), there are immigration parameters I, a CBI candidate B on the original space Omega, and a cumulant u such that: Fam.law satisfies IsPopulationConditioning; Fam.law.tilted is a probability; B.state is the population process; B.original x is Fam.law.tilted; the immigration mechanism of I is the size-biased immigration mechanism of T (drift = gaussian variance, jumps = z-weighted); phi_I(theta) = deriv psi(theta) - rho for theta > 0 (Proved donor ae806a23); and the CBI Laplace identity holds AT the given x > 0 (the inline formula is the body of Immigration.HasCBILaplace restricted to x). The Laplace identity is asserted only at the given x > 0, NOT for all x: the forall-x form is the clause that is false as published in the path-space child pathspace_cbi_realisation (522d36c3, starts_at at x = 0 countermodel), and the x = 0 entrance law is unbuilt. The immigration triplet is supplied by the Proved donors 2878bef4 (A-10) and 21581ffa; the one-time marginal is the Proved donor f334428b, citable here because Fam.law is a CandidateLaw on Omega satisfying IsPopulationConditioning. The existential-Fam form of this card is the conjunction of Lane 3's result_10_12_v3-style card (2919a63b) with this card.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.13; re-pointed onto the Round-21 tilted family (Round 21, Lane 4). Published card result_10_13 is 2122e72b.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
import Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet
import Theorems.hex_21.hex_58.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_triplet
import Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
import Theorems.hex_f3.hex_34.Thm_Kyprianou_Ch10_Grey_population_conditioned_laplace_on_history
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Draft.result_10_13_v3 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
      ∀ Fam : Kyprianou.Ch10.Round21.TiltedFamily Y ρ x,
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw Ω)
          (u : Time → Time → Time),
          Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y ρ x Fam.law ∧
          Fam.law.tilted Set.univ = 1 ∧
          B.state = Y.process ∧
          B.original x = Fam.law.tilted ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          ∀ (t θ : Time),
            (∫⁻ ω, expNegMass θ (B.state t ω) ∂ B.original x) =
              expNegMass (u t θ) (x : Mass) *
                Immigration.expNegExtended
                  (∫⁻ s in Set.Icc (0 : ℝ) (t : ℝ),
                    Immigration.phi I (u (t - Real.toNNReal s) θ) ∂
                      (volume : Measure ℝ)) := by
  sorry
