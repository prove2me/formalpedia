-- Prove2me | Theorems.hex_58.hex_1f.Thm_Kyprianou_Ch10_Round21_result_10_14_v2
-- name    : Kyprianou.Ch10.Round21.result_10_14_v2
-- status  : Open
-- author  : @pageman
-- created : 2026-12-08T03:33:28.695567+00:00
-- url     : https://prove2.me/theorems/581fd279-50c7-5657-a1e0-641fb0db21dd
-- title:
--   Lemma 10.14 re-pointed onto the time-indexed family
-- statement:
--   Lemma 10.14 with the conditioning interface repaired. The source type carries the Levy path law and the population law as two families over the initial mass, but each member of those families again carries a single tilted measure that is asked to be the density tilt at every time; the repair indexes the tilted law by time inside each member. The path-measure equality between the Levy path law and the population law is then read off the family at each time. The donors are Bridges.conditioned_levy_never_strict_negative and Exercise102Repair.actual_conditioned_levy_occupation_density, with the marked-Poisson law as the hidden donor.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction levyDensity)

/-- Lemma 10.14 re-pointed onto the time-indexed family.

The source type carries the Levy path law and the population law as two
families over the initial mass, but each member of those families again
carries a single tilted measure that is asked to be the density tilt at every
time; the defect certificate
`Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts` shows that
such a measure can only be the original law, so the conditioning is trivial.
The repair indexes the tilted law by time inside each member:
`Conditioning.CandidateLaw` becomes
`Kyprianou.Ch10.Round21.ConditionedLawFamily`.

The source type is otherwise kept clause by clause.  The conditioned
probability becomes mass one at every time, the two tilt equalities are read
off the family at the time they mention, and the two path-measure equalities
- the Levy path law against the population law, and the reversed Lamperti
path against the killed Levy path - are read off the family at every time,
which is what the single-measure version asked for implicitly, because the
single measure was supposed to be the tilt at every time. -/

theorem Kyprianou.Ch10.Round21.result_10_14_v2 :
    ∀ (ΩX ΩY : Type) (mX : MeasurableSpace ΩX) (mY : MeasurableSpace ΩY),
    letI : MeasurableSpace ΩX := mX
    letI : MeasurableSpace ΩY := mY
    ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY) (T : Mechanism.Parameters)
      (XC : Time → Kyprianou.Ch10.Round21.ConditionedLawFamily ΩX)
      (YC : Time → Kyprianou.Ch10.Round21.ConditionedLawFamily ΩY),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
      HasBranching Y → HasPathMarkov Y →
      HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      CriticalMechanism (Mechanism.psi T) →
      T.killing = 0 →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      (∀ x : Time, 0 < x →
        (XC x).original = X.law (x : ℝ) ∧
        (YC x).original = Y.law x ∧
        (∀ t : Time, (XC x).tilted t Set.univ = 1) ∧
        (∀ t : Time, (YC x).tilted t Set.univ = 1) ∧
        (∀ (t : Time) (A : Set ΩX), 0 < t →
          @MeasurableSet ΩX ((XC x).filtration t) A →
          (XC x).tilted t A =
            ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
        (∀ (t : Time) (A : Set ΩY), 0 < t →
          @MeasurableSet ΩY ((YC x).filtration t) A →
          (YC x).tilted t A =
            ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
      (∀ x : Time, 0 < x →
        (∀ u : Time,
          ((XC x).tilted u).map
            (fun ω : ΩX => fun t : Time =>
              ENNReal.ofReal
                (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
          ((YC x).tilted u).map (fun ω : ΩY => fun t : Time => Y.process t ω))) ∧
      (∀ x : Time, 0 < x →
        (∀ u : Time,
          ((YC x).tilted u).map
            (fun ω : ΩY => fun t : Time => encodeKilled (lampertiReverse Y ω t)) =
          ((XC x).tilted u).map
            (fun ω : ΩX => fun t : Time =>
              encodeKilled (Killing.atLifetime X.path
                (Levy.firstStrictNegative X.path) t ω)))) := by
  sorry
