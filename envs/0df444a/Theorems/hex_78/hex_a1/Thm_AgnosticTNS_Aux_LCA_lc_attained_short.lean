-- Prove2me | Theorems.hex_78.hex_a1.Thm_AgnosticTNS_Aux_LCA_lc_attained_short
-- name    : AgnosticTNS.Aux.LCA.lc_attained_short
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:37.957932+00:00
-- url     : https://prove2.me/theorems/78a169d7-dffe-52e8-9024-7a28395a429f
-- title:
--   $\mathrm{lc}_{d,\chi}(G)$ is attained by a normalised sequence of length $\le 2n-1$
-- statement:
--   This is the consequence of Remark 2.6 for the learning complexity of a graph.
--
--   Let $G$ be a graph on $[n]$ with $n\ge1$, and let $d,\chi\in\mathbb N$. The learning complexity $\mathrm{lc}_{d,\chi}(G)=\min_{\mathcal L}\mathrm{lc}_{d,\chi}(\mathcal L)$ of Eq. (4.47) is attained by a normalised learning sequence of length at most $2n-1$: there is a normalised learning sequence $\mathcal L$ for $G$ with
--
--   $$
--   L\le 2n-1\qquad\text{and}\qquad \mathrm{lc}_{d,\chi}(\mathcal L)=\mathrm{lc}_{d,\chi}(G).
--   $$
--
--   Thus one may restrict, without loss, to normalised learning sequences whose length is linear in $n$. This is what keeps the factor $L^3$ in the copy bounds of Theorems 3.6 and 4.8 polynomial in $n$.
--
--   **Formalization Note** `lcGraph` is an `sInf` over all learning sequences, with the uniform rank bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$. The proof imports the platform theorems `AgnosticTNS.Aux.NRM.normalise` (normalisation does not increase the learning complexity) and `AgnosticTNS.Aux.LEN.normalised_length_le` ($L\le2n-1$).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 2.6 (p.14) with Eq. (4.47) (p.32)

import Mathlib
import Theorems.hex_62.hex_9b.Thm_AgnosticTNS_Aux_NRM_normalise
import Theorems.hex_45.hex_82.Thm_AgnosticTNS_Aux_LEN_normalised_length_le
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.LCA

theorem lc_attained_short {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (G : SimpleGraph (Fin n)) (χ : ℕ) :
    ∃ Ls : LearningSequence n, IsNormalised Ls ∧ Ls.L ≤ 2 * n - 1 ∧
      lcSeq d Ls (rr G χ Ls) = lcGraph d G χ := by sorry

end AgnosticTNS.Aux.LCA
