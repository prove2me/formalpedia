-- Prove2me | Theorems.hex_d7.hex_54.Thm_ssc_path_to_cycle
-- name    : ssc_path_to_cycle
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.20223+00:00
-- url     : https://prove2.me/theorems/d75417ab-9aad-505e-b334-e5f4c6aed85b
-- title:
--   Hamiltonian paths with preserved endpoints give Hamiltonian cycles
-- statement:
--   Assume a collection of subgraphs of a directed graph preserves a spanning path for each feasible pair of endpoints. The original graph is Hamiltonian exactly when some subgraph together with one original arc is Hamiltonian. The path in the subgraph may differ from the original path.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Lemma 5.1, closing an endpoint-preserved path, p. 10

import Definitions.hex_28.hex_9f.Def_SscInputs

theorem ssc_path_to_cycle {n : ℕ} (E : Ssc.Arcs (n+1)) (blocks : Finset (Ssc.Arcs (n+1)))
    (hsub : ∀ B ∈ blocks, B ⊆ E)
    (keep : ∀ p : Equiv.Perm (Fin (n+1)), Ssc.pathAlong E p →
      ∃ B ∈ blocks, ∃ r : Equiv.Perm (Fin (n+1)), Ssc.pathAlong B r ∧
        r 0 = p 0 ∧ r (Fin.last n) = p (Fin.last n)) :
    Ssc.Hamiltonian E ↔ ∃ B ∈ blocks, ∃ e ∈ E, Ssc.Hamiltonian (insert e B) := by sorry
