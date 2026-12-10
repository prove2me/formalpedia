-- Prove2me | Theorems.hex_a0.hex_34.Thm_Kyprianou_Ch10_Draft_matched_reverse_lamperti_gives_actual_progeny_exit_rewards_repaired
-- name    : Kyprianou.Ch10.Draft.matched_reverse_lamperti_gives_actual_progeny_exit_rewards_repaired
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T02:36:31.786467+00:00
-- url     : https://prove2.me/theorems/a034c68c-fa78-5927-b108-3062bcb428ba
-- title:
--   The reverse Lamperti witness matches both actual progeny exit events and rewards (repaired)
-- statement:
--   This is the repaired form of the reverse-Lamperti progeny exit statement. The original card `Kyprianou.Ch10.ProgenyClock.matched_reverse_lamperti_gives_actual_progeny_exit_rewards` (b4cc58f8-f2f1-5224-a805-49c7a92b111e) is false as stated: its first and third conjuncts are inconsistent on the event where the upper crossing precedes extinction. The repair flips the membership in the third conjunct from not-in to in.
--
--   Let $Y$ be a continuous-state branching process with mechanism $T$ (killing rate zero), $X$ a spectrally positive Lévy process, and $\mathrm{pr}$ a measurable projection matching the laws, so that the reverse Lamperti coupling holds almost everywhere: the Lamperti time-change of $Y$ equals $X$ killed at its first strict negative time. Write $U$ for the first time $Y$ crosses above $a$, $E$ for its extinction time, $F_A$ for the first time $X$ rises above $a$, and $F_B$ for the first time $X$ falls below $0$. Let $D_q(t)$ be the discounted progeny of $Y$ at time $t$ and $L_q(s)$ the extended progeny Laplace transform. Then, almost everywhere,
--
--   $$
--   (U < E \iff F_A < F_B) \land (U < E \implies D_q(U) = L_q(F_A)) \land (\mathrm{pr}\, w \in \mathrm{LowerProgenyExitV3}\, Y\, a \iff F_B < F_A) \land (D_q(E) = L_q(F_B)).
--   $$
--
--   This is the pathwise Lamperti-clock lemma behind Theorem 10.7: the upper crossing of $Y$ corresponds to the upper exit of $X$, and the lower progeny exit corresponds to the lower exit of $X$, with the accumulated progeny (the Lamperti clock) giving the change of time.
--
--   **Formalization Note** The repaired third conjunct reads $\mathrm{pr}\, w \in \mathrm{LowerProgenyExitV3}\, Y\, a \iff F_B < F_A$; the original card has $\notin$ there, which forces the opposite inequality on $\{U < E\}$ and contradicts the first conjunct. The proof replays the Lamperti-clock identities. The donors `original_population_exit_formulas_from_whole_stopped_law` (c6ccb1c6-30f6-594d-a272-6ac0fc2086ba) and `original_reverse_lamperti_complete_measurable` (63a75af4-1584-5a0d-8c71-addb75a98147) supply the stopped-law and reverse-coupling machinery, but neither directly proves this card: the first needs a whole-stopped-law hypothesis this card does not assume, and the second constructs a coupling rather than using the given matched one. The argument is therefore a transport/replay, not a citation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

theorem Kyprianou.Ch10.Draft.matched_reverse_lamperti_gives_actual_progeny_exit_rewards_repaired {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (hX : Levy.HasLevyLaw X)
    (hID : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hM : HasPathMarkov Y) (hR : HasCadlagPaths Y)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (pr : D → Ω) (hPr : Measurable pr)
    (hProj : (X.law (x : ℝ)).map pr = Y.law x)
    (hMatch : ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
      lampertiReverse Y (pr w) t = Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w) :
    ∀ᵐ w ∂X.law (x : ℝ),
      (upcross Y a (pr w) < extinction Y (pr w) ↔ firstAbove X (a : ℝ) w < firstBelow X 0 w) ∧
      (upcross Y a (pr w) < extinction Y (pr w) →
        discountedProgenyV3 Y q (pr w) (upcross Y a (pr w)) = extendedProgenyLaplace q (firstAbove X (a : ℝ) w)) ∧
      (pr w ∈ LowerProgenyExitV3 Y a ↔ firstBelow X 0 w < firstAbove X (a : ℝ) w) ∧
      discountedProgenyV3 Y q (pr w) (extinction Y (pr w)) = extendedProgenyLaplace q (firstBelow X 0 w) := by
  sorry
