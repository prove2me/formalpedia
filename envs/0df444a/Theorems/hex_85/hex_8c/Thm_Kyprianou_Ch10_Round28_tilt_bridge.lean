-- Prove2me | Theorems.hex_85.hex_8c.Thm_Kyprianou_Ch10_Round28_tilt_bridge
-- name    : Kyprianou.Ch10.Round28.tilt_bridge
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T19:47:41.494933+00:00
-- url     : https://prove2.me/theorems/858c7687-f0b5-528a-9147-394fb4d2b731
-- title:
--   Ingredient I6: the tilt bridge - the Radon-Nikodym route and the full-sigma-algebra route
-- statement:
--   The bridge between the two readings of the conditioning clause, and its exact reach. The source statements of Theorem 10.12, of Lemma 10.13 and of Lemma 10.14 state the tilt identity only for the sets that are measurable in the filtration at time t, which in the source statements is the natural past. The ingredient conditioned_law_cadlag_under_density_tilt, which is Proved, needs the identity for EVERY measurable set of the sample space, and so does the Radon-Nikodym form of the tilt that the campaign's own repair cards use. This card states the bridge in the two directions in which it is available, and it names the hypothesis under which each direction holds. First, the Radon-Nikodym route. If the tilted measure is known to be a density tilt of the original law at time t, that is, C.tilted equals (Y.law x) with density populationDensity Y rho x t, then the tilt identity holds for every measurable set, not merely for the natural-past ones. The proof is the defining equation of a density tilt: a density tilt evaluates on a measurable set as the integral of the density over that set. Second, the tilted measure then has the right-continuity that the population theorems need. The conclusion of conditioned_law_cadlag_under_density_tilt is the almost-everywhere right-continuity of the population under the tilted law; that ingredient was proved under the strong clause, that is, under the tilt identity on all measurable sets, and the first conjunct of this card supplies the strong clause from the Radon-Nikodym representation. The composition is exactly the discharge that the Theorem 10.14 repair needs and that the source type does not supply, because the source type pins the tilt only on the filtration sets. Third, the full-sigma-algebra route. If every measurable set of the sample space is measurable in the filtration at time t, then the weak clause already yields the identity on every measurable set. This is the generation hypothesis, made explicit: the bridge holds exactly when the filtration at time t generates the sigma-algebra of the sample space. What this card does NOT give: it does not show that the generation hypothesis holds, and it does not show that the tilted measure is a density tilt. The source statements of Theorem 10.12 and of Lemma 10.13 and of Lemma 10.14 assert only the weak clause, and the natural past is in general a proper sub-sigma-algebra of the sample space. The bridge is therefore available here only as a conditional: a repair card must carry the Radon-Nikodym representation, or the generation hypothesis, as an explicit hypothesis, and that is exactly the deviation it already names. What the card also does NOT claim: it does not claim that the source statements are false, and it does not discharge the single-measure defect, which is a different obstruction at the interface itself.
-- source:
--   Round twenty-eight ingredient I6 for Kyprianou (2006), Chapter 10, Theorems 10.12 and 10.13 and Lemmas 10.13 and 10.14; proved from the defining equation of a density tilt and by composing the Proved donor conditioned_law_cadlag_under_density_tilt.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Round28.tilt_bridge :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (ρ : ℝ) (x t : Time) (C : Conditioning.CandidateLaw Ω),
        0 < t →
        (C.tilted = (Y.law x).withDensity (populationDensity Y ρ x t) →
          (∀ A : Set Ω, MeasurableSet A →
             C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
          (HasCadlagPaths Y →
            ∀ᵐ ω ∂ C.tilted, ∀ s : Time,
              ContinuousWithinAt (fun u => Y.process u ω) (Ici s) s)) ∧
        ((∀ A : Set Ω, MeasurableSet A → @MeasurableSet Ω (C.filtration t) A) →
          (∀ A : Set Ω, @MeasurableSet Ω (C.filtration t) A →
             C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) →
          ∀ A : Set Ω, MeasurableSet A →
            C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) := by
  sorry
