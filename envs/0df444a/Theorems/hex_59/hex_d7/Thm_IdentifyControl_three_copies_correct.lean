-- Prove2me | Theorems.hex_59.hex_d7.Thm_IdentifyControl_three_copies_correct
-- name    : IdentifyControl.three_copies_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:44:47.116758+00:00
-- url     : https://prove2.me/theorems/59d70dd9-4011-5eb9-be7c-b491931a1b3a
-- title:
--   Correctness of the three-copy reduction (Theorem C.2)
-- statement:
--   This is the correctness of the three-copy reduction in the proof of Theorem C.2: Forbidden Pairs $s$-$t$ Path Interdiction reduces to the forbidden-pairs identification problem, with every forbidden pair meeting the prescribed arc set.
--
--   Let $D = (V, E)$ be a finite digraph with nodes $s \neq t$, let $\mathcal F$ be a family of forbidden arc pairs, and let $\mathcal P_{\mathcal F}$ be the set of $s$-$t$-paths of $D$ that contain no pair of $\mathcal F$ entirely. Assume that every arc of $D$ lies on some path in $\mathcal P_{\mathcal F}$ (the restriction of Theorem C.1). Let $(D', s', t', \mathcal F', \bar E)$ be the three-copy instance, with $\bar E = E_2$, and let $\mathcal P'_{\mathcal F'}$ be the set of valid $s'$-$t'$-paths of $D'$. Then for every $k \in \mathbb N$:
--
--   1. there is $S' \subseteq E'$ with $|S'| \le k$ such that $S' \cup \bar E$ is identifying for $\{\mathbf 1_P : P \in \mathcal P'_{\mathcal F'}\}$ if and only if there is $S \subseteq E$ with $|S| \le k$ such that
--   $$
--   P \cap S \neq \emptyset \quad \text{for all } P \in \mathcal P_{\mathcal F};
--   $$
--   2. every arc of $D'$ lies on some path in $\mathcal P'_{\mathcal F'}$;
--   3. every forbidden pair of $\mathcal F'$ has an arc in $\bar E$.
--
--   Part 1 is the reduction of Theorem C.2, and parts 2 and 3 are the restrictions under which the source states Theorem C.2. Together with the switch-gadget reduction of Theorem C.4 they carry the $\Sigma_2^P$-hardness of Forbidden Pairs Path Interdiction over to the identifying-set completion problem.
--
--   **Formalization Note** The forbidden pairs are given by a list `L` of ordered arc pairs, with `FpL L` the family $\{\{x, y\} : (x, y) \in L\}$. The list `allE` must contain every arc, so that the pairs of $\mathcal F'$ can be listed. The order of the pair $\{e_c, e'_2\}$ in the list places the arc of $\bar E$ second.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.2 (construction and Claim C.3), pp. 22-24 (PDF 23-25)

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies

set_option autoImplicit false

namespace IdentifyControl

open ThreeCopies

theorem three_copies_correct {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (s t : V) (allE : List E) (L : List (E × E)) (k : ℕ)
    (hst : s ≠ t) (hall : ∀ e, e ∈ allE)
    (hcov : ∀ e, ∃ P, D.IsValidPath s t (FpL L) P ∧ e ∈ P) :
    ((∃ S' : Finset (Fin 3 × E), S'.card ≤ k ∧
        IsIdentifying ((D2 D s t).XvalidPath (0, s) (2, t) (FpL (L2 D allE L))) (S' ∪ Eb2)) ↔
      (∃ S : Finset E, S.card ≤ k ∧ ∀ P, D.IsValidPath s t (FpL L) P → ∃ e ∈ P, e ∈ S)) ∧
    (∀ x, ∃ P', (D2 D s t).IsValidPath (0, s) (2, t) (FpL (L2 D allE L)) P' ∧ x ∈ P') ∧
    (∀ x y, (x, y) ∈ L2 D allE L → y ∈ (Eb2 : Finset (Fin 3 × E))) := by sorry

end IdentifyControl
