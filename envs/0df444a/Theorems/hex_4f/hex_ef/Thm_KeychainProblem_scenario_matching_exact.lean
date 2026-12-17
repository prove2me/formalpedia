-- Prove2me | Theorems.hex_4f.hex_ef.Thm_KeychainProblem_scenario_matching_exact
-- name    : KeychainProblem.scenario_matching_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:48:47.159487+00:00
-- url     : https://prove2.me/theorems/4fefd716-4889-5991-bd62-9c84866caa6d
-- title:
--   The scenario-prefix graph preserves the Bayes optimum
-- statement:
--   For a valid scenario distribution, form the weighted graph on keys and observation prefixes, with one type per scenario. Its right-hand type sets form a laminar family and its maximum matching weight satisfies
--   $$
--   \max_M w(M)=\operatorname{OPT}_{\rm scenarios}.
--   $$
--   For every feasible matching, the Protocol 2 table that chooses the key matched to each prefix earns exactly the matching's weight. This supplies both value comparisons in the first reduction.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Steps 1 and 2, pp. 11–12 (expected-reward identity and Lemma 1).

import Definitions.hex_30.hex_31.Def_KeychainProblem_ScenarioGraph
open KeychainProblem KeychainProblem.ScenarioGraph

theorem KeychainProblem.scenario_matching_exact (I : ScenInst) (hI : I.Valid) :
    (graph I).Valid ∧ (graph I).opt = scenOPT I ∧
      ∀ M, (graph I).IsLaminarMatching M →
        (graph I).weight M = scenReward I (protocol2 (tablePolicy (table I M))) := by sorry
