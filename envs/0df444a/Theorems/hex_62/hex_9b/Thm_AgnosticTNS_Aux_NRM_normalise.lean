-- Prove2me | Theorems.hex_62.hex_9b.Thm_AgnosticTNS_Aux_NRM_normalise
-- name    : AgnosticTNS.Aux.NRM.normalise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:03.852545+00:00
-- url     : https://prove2.me/theorems/629bf17a-a684-586b-9efc-72b056b021b1
-- title:
--   Every learning sequence can be normalised without increasing learning complexity
-- statement:
--   This is the normalisation step of Remark 2.6.
--
--   Let $\mathcal L=(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence for a graph on $[n]$. A step with $F_i=\emptyset$ and $I_i=\{j\}$ introduces no vertices and merely repeats its child, since $S_i=S_j$. Removing such steps by identifying each with its child produces a *normalised* learning sequence $\mathcal L'=(S'_{i'},I'_{i'},F'_{i'})_{i'=1}^{L'}$, one with no step of this kind, such that:
--
--   1. $L'\le L$;
--   2. every step $i'$ of $\mathcal L'$ is a copy of some step $i$ of $\mathcal L$:
--   $$
--   S'_{i'}=S_i,\qquad F'_{i'}=F_i,\qquad \{S'_{c}:c\in I'_{i'}\}=\{S_c:c\in I_i\};
--   $$
--   3. consequently, for every local dimension $d$, graph $G$ and bond dimension $\chi$, with the uniform rank bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$,
--   $$
--   \mathrm{lc}_{d,\chi}(\mathcal L')\le\mathrm{lc}_{d,\chi}(\mathcal L).
--   $$
--
--   Together with the length bound $L'\le 2n-1$ for normalised sequences, this shows that learning sequences may be assumed to have length at most $2n-1$ without loss in learning complexity.
--
--   **Formalization Note** `IsNormalised` says that no step has $F_i=\emptyset$ and $|I_i|=1$. `lcSeq d Ls (rr G χ Ls)` is $\max_i(a_i+q_i)$ with $q_i=\lceil\log_d r_i\rceil$ and $a_i=|F_i|+\sum_{j\in I_i}q_j$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 2.6 (Length of a learning sequence), p.14

import Mathlib
import Definitions.hex_01.hex_71.Def_AgnosticTNS_Supplement_IsNormalised
import Definitions.hex_6d.hex_05.Def_AgnosticTNS_Supplement_lcSeq
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.NRM

theorem normalise {n : ℕ} (Ls : LearningSequence n) :
    ∃ Ls' : LearningSequence n, IsNormalised Ls' ∧ Ls'.L ≤ Ls.L ∧
      (∀ i' : Fin Ls'.L, ∃ i : Fin Ls.L, Ls'.S i' = Ls.S i ∧ Ls'.F i' = Ls.F i ∧
        (Ls'.I i').image Ls'.S = (Ls.I i).image Ls.S) ∧
      ∀ (d : ℕ) (G : SimpleGraph (Fin n)) (χ : ℕ), lcSeq d Ls' (rr G χ Ls') ≤ lcSeq d Ls (rr G χ Ls) := by sorry

end AgnosticTNS.Aux.NRM
