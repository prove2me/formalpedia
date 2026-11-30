-- Prove2me | Theorems.hex_b9.hex_75.Thm_BinaryTreeAutomata_Automaton_uniform_acceptance_machine
-- name    : BinaryTreeAutomata.Automaton.uniform_acceptance_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:58:08.432862+00:00
-- url     : https://prove2.me/theorems/b975085c-f5de-5db9-be9c-8bf8af41f5eb
-- title:
--   Uniform binary-Turing acceptance for arbitrary finite deterministic tree automata
-- statement:
--   One binary Turing machine serves every leaf alphabet, node alphabet, finite deterministic bottom-up tree automaton and input tree. On the explicit table encoding it returns the acceptance bit in at most $32(k+1)^3(m+1)$ steps for an enumeration of $k$ states and a tree of $m$ nodes. Tables appear explicitly at their operation nodes.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_98.hex_be.Def_BinaryTreeAutomata_ExplicitAutomata
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open BinaryTreeAutomata

namespace BinaryTreeAutomata.Automaton

theorem uniform_acceptance_machine :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (L B : Type) (A : Automaton L B) (t : Term L B),
      HMBinPacking.OutputsWithin M (A.acceptingTables t).encode [A.accept (A.eval t)]
        (32 * (A.states.length+1)^3 * (t.nodes+1)) := by sorry

end BinaryTreeAutomata.Automaton
