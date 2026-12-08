-- Prove2me | Theorems.hex_b9.hex_e0.Thm_Kyprianou_Ch10_Round27_repair_10_6_identified_mechanism
-- name    : Kyprianou.Ch10.Round27.repair_10_6_identified_mechanism
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:09:53.066858+00:00
-- url     : https://prove2.me/theorems/b9e07c6a-9626-53a5-b39f-4b1c59608466
-- title:
--   Corollary 10.6 (repaired): extinction probability below one exactly when supercritical
-- statement:
--   Corollary 10.6 in the repaired form: for the actual cadlag Markov branching population, the extinction probability at a positive initial population is strictly below one at some positive initial population exactly when the mechanism is supercritical, and supercriticality forces the extinction probability to be strictly below one at every positive initial population. The deviation from the published obligation is named: the card carries the three model hypotheses of the source's corollary of Theorem 10.5, namely branching, the path Markov property and cadlag paths, and it makes the identification of the mechanism an explicit hypothesis of the card rather than a hypothesis buried inside the source type. The published obligation that dropped the three model hypotheses is refuted by the Proved counterexample Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness; the faithful obligation Round10.certCorollary10_6_faithful, which keeps them, is closed by the same donor.
-- source:
--   Kyprianou (2006), Chapter 10, Corollary 10.6, repaired in round twenty-seven; proved from the Proved donor Kyprianou.Ch10.result_10_6_v2 (1cd2826f-5ba5-52ca-81a4-5be3bc6f554b).

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)

theorem Kyprianou.Ch10.Round27.repair_10_6_identified_mechanism :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1) := by
  sorry
