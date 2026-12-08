-- Prove2me | Theorems.hex_7a.hex_ed.Thm_Kyprianou_Ch10_Round21_result_10_13_v2
-- name    : Kyprianou.Ch10.Round21.result_10_13_v2
-- status  : Open
-- author  : @pageman
-- created : 2026-12-08T03:31:47.131625+00:00
-- url     : https://prove2.me/theorems/7aedec3c-0d68-58a5-84e1-8bc328e621ba
-- title:
--   Lemma 10.13 re-pointed onto the time-indexed family
-- statement:
--   Lemma 10.13 with the conditioning interface repaired. The source type asks a single measure Conditioning.CandidateLaw to be the size-biased density tilt at every time and also asks the size-biased immigration law at time x to equal that single measure; the repair indexes the conditioned law by time, so the immigration law is C.tilted x and the conditioned mass is one at every time. The remaining content of the leaf is unchanged: the immigration mechanism is the size-biased one, and the CBI Laplace functional holds. The donors are Grey.size_biased_immigration_triplet and Grey.tilted_population_immigration_laplace_positi, and the law itself is the hidden donor SkipFreeFluct.MBI.theorem_5_4_gf, whose discrete-time queue is the part that does not transplant.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction sizeBiasedImmigration)

/-- Lemma 10.13 re-pointed onto the time-indexed family.

The source type asks a single measure `Conditioning.CandidateLaw` to be the
size-biased density tilt at every time, which the defect certificate
`Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts` shows is
impossible unless the population never changes.  The repair indexes the
conditioned law by time: the single-measure interface
`Conditioning.CandidateLaw` becomes
`Kyprianou.Ch10.Round21.ConditionedLawFamily`, so the immigration law at the
conditioning time is `C.tilted x` and the conditioned mass is one at every
time.  Every other clause of the source type is kept unchanged: the
immigration mechanism is the size-biased one, the Laplace exponent of the
mechanism is read off the derivative of the branching mechanism minus the
right slope, and the CBI Laplace functional holds. -/

theorem Kyprianou.Ch10.Round21.result_10_13_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (I : Immigration.Parameters) (B : Immigration.CBIRaw Ω)
          (u : Time → Time → Time),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          B.state = Y.process ∧
          B.original x = C.tilted x ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I u := by
  sorry
