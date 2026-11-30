-- Prove2me | Theorems.hex_c3.hex_96.Thm_AgnosticTNS_Aux_P533_path_resource_bound
-- name    : AgnosticTNS.Aux.P533.path_resource_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:13:35.268342+00:00
-- url     : https://prove2.me/theorems/c3961abc-1c03-5675-9e01-03ada866cf93
-- title:
--   Path schedule resource bound $r_i d^{a_i}\le\chi^c d^{\kappa_c+1}$ (Eq. 5.33)
-- statement:
--   This is Eq. (5.33) of Remark 5.13: the precise learning-sequence bound applied to the path schedule recovers the MPS dependence of Theorem 6.16.
--
--   Let $G$ be a graph on $[n]$ with $n\ge1$, let $d\ge2$ and $\chi\ge1$, and let $\pi$ be a linear ordering of the vertices with cutwidth $c=\mathrm{cw}(\pi)$. Put $\kappa_c=\max\{1,\lceil c\log_d\chi\rceil\}$. Then there is a learning sequence of length $L=n$ (the path schedule $S_i=\{v_1,\dots,v_i\}$, $F_i=\{v_i\}$, $I_i=\{i-1\}$) whose rank bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$ and active sizes $a_i$ satisfy, for every step $i$,
--
--   $$
--   r_i\,d^{a_i}\ \le\ \chi^{c}\,d^{\kappa_c+1}.
--   $$
--
--   Through the copy bound (4.73) of Theorem 4.8, this gives the factor $\chi^c d^{\kappa_c+1}$ of the sequential MPS reduction.
--
--   **Formalization Note** $\lceil c\log_d\chi\rceil$ is written `Nat.clog d (χ ^ cwOrd G π)`. The proof imports the platform theorem `AgnosticTNS.Aux.PTH.path_schedule_bounds` (Eqs. (5.31)–(5.32)).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.13, Eq. (5.33), p.45

import Mathlib
import Theorems.hex_df.hex_1b.Thm_AgnosticTNS_Aux_PTH_path_schedule_bounds
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.P533

theorem path_resource_bound {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hn : 0 < n) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∃ Ls : LearningSequence n, Ls.L = n ∧ ∀ i : Fin Ls.L,
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        χ ^ cwOrd G π * d ^ (max 1 (Nat.clog d (χ ^ cwOrd G π)) + 1) := by sorry

end AgnosticTNS.Aux.P533
