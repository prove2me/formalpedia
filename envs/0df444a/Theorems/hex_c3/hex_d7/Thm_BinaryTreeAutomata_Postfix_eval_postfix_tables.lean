-- Prove2me | Theorems.hex_c3.hex_d7.Thm_BinaryTreeAutomata_Postfix_eval_postfix_tables
-- name    : BinaryTreeAutomata.Postfix.eval_postfix_tables
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:31:03.130367+00:00
-- url     : https://prove2.me/theorems/c3d7329c-c421-44f8-8efa-e858be99ce43
-- title:
--   One finite-alphabet Turing machine for bottom-up evaluation of finite tree automata
-- statement:
--   A single binary multitape stack Turing machine evaluates every well-formed binary tree of explicit finite transition tables. It returns the root state in unary. The run takes at most one transition per three-bit instruction token plus one transition to halt. Both its input and work stacks use a Boolean alphabet, and its finite control is independent of the states, transition tables and tree.
-- source:
--   Bottom-up finite tree automata on binary terms. Auxiliary lemma for Chakraborty, Ordyniak and Siebertz, arXiv:2610.41974, Theorem 2.8, p. 17.

import Mathlib
import Definitions.hex_b3.hex_b4.Def_BinaryTreeAutomata_PostfixTables
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open BinaryTreeAutomata BinaryTreeAutomata.TableTree

namespace BinaryTreeAutomata.Postfix

theorem eval_postfix_tables :
    ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (t : TableTree) (q : ℕ), t.Evaluates q →
        HMBinPacking.OutputsWithin M t.encode (stateWord q) (t.tokens.length + 1) := by sorry

end BinaryTreeAutomata.Postfix
