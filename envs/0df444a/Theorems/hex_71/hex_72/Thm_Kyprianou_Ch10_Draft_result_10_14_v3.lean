-- Prove2me | Theorems.hex_71.hex_72.Thm_Kyprianou_Ch10_Draft_result_10_14_v3
-- name    : Kyprianou.Ch10.Draft.result_10_14_v3
-- status  : Open
-- author  : @pageman
-- created : 2026-12-08T03:45:30.937851+00:00
-- url     : https://prove2.me/theorems/71727ea1-bddf-5c2f-bc9e-c66907a88a66
-- title:
--   Lemma 10.14 over the Round-21 tilted family (v3)
-- statement:
--   Lemma 10.14 (Kyprianou, Chapter 10) re-pointed onto the Round-21 tilted family (Definition 195715db). Under the hypotheses of the published card result_10_14 (8076d112) — a spectrally positive Levy process X with killed Laplace exponent T, a CSBP Y with identified mechanism T, critical mechanism, no killing, and the Grey integrability hypothesis — with the X-side CandidateLaw family XC hypothesised as in the published card (original law, conditioned probability, levyDensity density clause), for every initial mass x > 0 and every tilted family Fam : Round21.TiltedFamily Y 0 x at rho = 0, the two conditional Lamperti pushforward identities hold with Fam.law.tilted in place of the published card's (YC x).tilted: the forward identity (time-changed X under the tilted law equals the population process under the tilted law) and the reverse identity (killed Lamperti reverse of Y under the tilted law equals the killed X under the tilted law). The Y-side density hypothesis of the published card is discharged by the family interface itself (Fam.law_original, Fam.law_agrees and Fam.density at rho = 0), so it is replaced by the Fam hypothesis rather than repeated. No-negative-jumps formulation per the documented source erratum and owner approval of 19 November 2026. The existential-Fam form of this card is the conjunction of Lane 3's card (2919a63b, at rho = 0) with this card.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.14; re-pointed onto the Round-21 tilted family (Round 21, Lane 4). Published card result_10_14 is 8076d112.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity populationDensity)

theorem Kyprianou.Ch10.Draft.result_10_14_v3 :
    ∀ (ΩX : Type) (mX : MeasurableSpace ΩX), letI : MeasurableSpace ΩX := mX
    ∀ (ΩY : Type) (mY : MeasurableSpace ΩY), letI : MeasurableSpace ΩY := mY
    ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
      (T : Mechanism.Parameters)
      (XC : Time → Conditioning.CandidateLaw ΩX),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
      HasBranching Y → HasPathMarkov Y →
      HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
      (∃ a : Time, 0 < a ∧
        (∫⁻ s in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal s) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      (∀ x : Time, 0 < x →
        (XC x).original = X.law (x : ℝ) ∧
        Conditioning.HasConditionedProbability (XC x) ∧
        (∀ (t : Time) (A : Set ΩX), 0 < t →
          @MeasurableSet ΩX ((XC x).filtration t) A →
          (XC x).tilted A =
            ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ))) →
      ∀ x : Time, 0 < x →
      ∀ Fam : Kyprianou.Ch10.Round21.TiltedFamily Y 0 x,
        ((XC x).tilted.map
          (fun ω : ΩX => fun t : Time =>
            ENNReal.ofReal
              (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
        Fam.law.tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω)) ∧
        (Fam.law.tilted.map
          (fun ω : ΩY => fun t : Time =>
            encodeKilled (lampertiReverse Y ω t)) =
        (XC x).tilted.map
          (fun ω : ΩX => fun t : Time =>
            encodeKilled (Killing.atLifetime X.path
              (Levy.firstStrictNegative X.path) t ω))) := by
  sorry
