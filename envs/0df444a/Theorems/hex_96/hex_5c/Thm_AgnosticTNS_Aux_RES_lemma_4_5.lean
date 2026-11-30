-- Prove2me | Theorems.hex_96.hex_5c.Thm_AgnosticTNS_Aux_RES_lemma_4_5
-- name    : AgnosticTNS.Aux.RES.lemma_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:57:08.681584+00:00
-- url     : https://prove2.me/theorems/965c431a-4947-578c-bedc-74116a8ae99f
-- title:
--   Residual invariant: $R_i\subseteq S_i$, $|R_i|\le p_i$, disjoint projections, $|M_i|\le a_i$
-- statement:
--   This is the combinatorial content of Lemma 4.5 (residual invariant) for Algorithm 2 (and Algorithm 1), whose runs process the steps of a learning sequence $(S_i,I_i,F_i)_{i=1}^L$ in order.
--
--   At step $i$ the algorithm forms the active subsystem $M_i=F_i\cup\bigcup_{j\in I_i}R_j$. If $|M_i|\le p_i$ it keeps $R_i=M_i$. Otherwise it keeps a residual set $R_i\subseteq M_i$ with $|R_i|=p_i$ and projects $Q_i=M_i\setminus R_i$ onto $|0\rangle$. For every admissible run (`Run.IsValid` with retained sizes $p_i$):
--
--   1. $R_i\subseteq S_i$ and $|R_i|\le p_i$ for every step $i$.
--   2. Every qudit of $S_i\setminus R_i$ has been projected by the time step $i$ is processed: it lies in $Q_k=M_k\setminus R_k$ for some step $k\le i$.
--   3. The projected sets $Q_i$ and $Q_j$ of distinct steps are disjoint. (At trivial steps $Q_i=\emptyset$.)
--   4. For every step $i$,
--   $$
--   |M_i|\ \le\ a_i=|F_i|+\sum_{j\in I_i}p_j .
--   $$
--
--   These facts are what make the cumulative postselection map well defined and the active subsystems small. They underlie the rank bound of Lemma 4.6 and the copy complexity of the realisable learner.
--
--   **Formalization Note** In the paper the retained size is $q_i=\lceil\log_d r_i\rceil$; here it is an arbitrary $p_i$, as in the definition `Run.IsValid` shared by Algorithms 1 and 2. Part 2 is the set-level form of "has been projected onto $|0\rangle$ in the current postselected branch".
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 4.5 (Residual invariant) and Eq. (4.49), p.34

import Mathlib
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
open AgnosticTNS

namespace AgnosticTNS.Aux.RES

theorem lemma_4_5 {d n : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ)
    (hv : run.IsValid p Λ) :
    (∀ i, run.R i ⊆ Ls.S i ∧ (run.R i).card ≤ p i) ∧
    (∀ i, ∀ v ∈ Ls.S i, v ∉ run.R i → ∃ k ≤ i, v ∈ Mset Ls run.R k \ run.R k) ∧
    (∀ i j, i ≠ j → Disjoint (Mset Ls run.R i \ run.R i) (Mset Ls run.R j \ run.R j)) ∧
    (∀ i, (Mset Ls run.R i).card ≤ (Ls.F i).card + ∑ j ∈ Ls.I i, p j) := by sorry

end AgnosticTNS.Aux.RES
