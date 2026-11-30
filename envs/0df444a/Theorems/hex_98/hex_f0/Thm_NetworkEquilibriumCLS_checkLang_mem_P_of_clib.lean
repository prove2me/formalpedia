-- Prove2me | Theorems.hex_98.hex_f0.Thm_NetworkEquilibriumCLS_checkLang_mem_P_of_clib
-- name    : NetworkEquilibriumCLS.checkLang_mem_P_of_clib
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:49.849525+00:00
-- url     : https://prove2.me/theorems/98f02751-5382-5517-b923-7be2239c0fa3
-- title:
--   Checker languages of polynomial-time Boolean predicates are in P
-- statement:
--   Let $R \subseteq \{0,1\}^* \times \{0,1\}^*$ be a binary relation on bit strings, and let $c : \{0,1\}^* \times \{0,1\}^* \to \{\mathrm{true},\mathrm{false}\}$ be a Boolean-valued function such that
--
--   $$c(x,y) = \mathrm{true} \iff R(x,y) \qquad \text{for all } x, y.$$
--
--   If $c$ is computable in polynomial time by a multi-tape Turing machine (Complexitylib's `ComputableInPolyTime`, with the pair $(x,y)$ given in the standard pair encoding of two bit strings and the answer as an encoded Boolean), then the *checking language* of $R$ — the set of words over the alphabet $\{\bot\} \cup \{0,1\} \sqcup \{0,1\}$ that encode a pair $(x,y)$ with $R(x,y)$ — belongs to the class $\mathsf{P}$ of the one-tape model used by `CookPvsNP`.
--
--   This is the standard bridge used to show that a total search problem is in $\mathsf{TFNP}$-style classes: it turns a polynomial-time Boolean checker written as an ordinary computable function into membership of the checker language in $\mathsf{P}$. It is used for the solution checker of the DAG network congestion problem in Lemma 2.3 of the source.
--
--   **Formalization Note** The proof binarizes the three-letter alphabet, parses the binarized word back into a pair (rejecting malformed words), runs $c$ and appeals to `NadlerCLS.mem_P_of_bits` together with the Cook–Levin multitape simulation.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, Lemma 2.3 (verification of solutions in polynomial time); standard complexity-theory bridge

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Theorems.hex_db.hex_72.Thm_NadlerCLS_mem_P_of_bits
open Turing.MultiTapeTM

namespace NetworkEquilibriumCLS
theorem checkLang_mem_P_of_clib (R : List Bool → List Bool → Prop) (c : List Bool × List Bool → Bool)
    (hc : ComputableInPolyTime c (encPair encBits encBits) encBool)
    (hR : ∀ x y, c (x, y) = true ↔ R x y) :
    CookPvsNP.checkLang R ∈ CookPvsNP.P (Option (Bool ⊕ Bool)) := by sorry
end NetworkEquilibriumCLS
