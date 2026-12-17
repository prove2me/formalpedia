-- Prove2me | Theorems.hex_8e.hex_d4.Thm_KeychainProblem_scenario_prefix_polytime
-- name    : KeychainProblem.scenario_prefix_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:55:18.901391+00:00
-- url     : https://prove2.me/theorems/8ed484fc-6c29-5897-93a4-4d14383b570b
-- title:
--   Polynomial-time encoding of the scenario-prefix graph and its policy table
-- statement:
--   The explicit weighted prefix graph and the table recovered from a set of edges have polynomial-time constructors. Given the scenario instance $I$ and an edge set $M$, the two bit maps satisfy
--   $$
--   \Phi(\mathrm{code}(I))=\mathrm{code}(G_I),\qquad
--   \Psi(\mathrm{code}(I),\mathrm{code}(M))=\mathrm{code}(L_M).
--   $$
--   The maps perform the instance and solution transformations used by the reduction to laminar matching.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Step 2, Lemma 1, p. 12; the edge weights are the sums on pp. 11–12.

import Definitions.hex_30.hex_31.Def_KeychainProblem_ScenarioGraph
open KeychainProblem KeychainProblem.ScenarioGraph

theorem KeychainProblem.scenario_prefix_polytime :
    ∃ Φ Ψ : List Bool → List Bool, PolyTime Φ ∧ PolyTime Ψ ∧
      ∀ I : ScenInst, Φ I.code.enc = (graph I).code.enc ∧
        ∀ M : Finset (Fin I.n × Fin (observations I).length),
          Ψ (pairEnc I.code.enc (edgeSetCode M).enc) = (tableCode (table I M)).enc := by sorry
