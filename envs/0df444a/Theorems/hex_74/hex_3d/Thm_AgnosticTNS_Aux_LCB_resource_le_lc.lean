-- Prove2me | Theorems.hex_74.hex_3d.Thm_AgnosticTNS_Aux_LCB_resource_le_lc
-- name    : AgnosticTNS.Aux.LCB.resource_le_lc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:59.226141+00:00
-- url     : https://prove2.me/theorems/743d9bea-f9b9-5aed-a358-391c2ded1586
-- title:
--   $r_i d^{a_i}\le d^{\mathrm{lc}(\mathcal L)}$: from (4.73) to (4.74)
-- statement:
--   Let $(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence, $d\ge2$, and let $r_1,\dots,r_L\in\mathbb N$ be rank bounds (the uniform bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$ of (4.41) or the weighted bounds of (4.42)). With $q_i=\lceil\log_d r_i\rceil$, $a_i=|F_i|+\sum_{j\in I_i}q_j$ and the learning complexity $\mathrm{lc}(\mathcal L)=\max_i(a_i+q_i)$ of (4.45)–(4.46), every step satisfies
--
--   $$
--   r_i\,d^{a_i}\ \le\ d^{\,\mathrm{lc}(\mathcal L)} .
--   $$
--
--   This is the step from the precise copy bound (4.73) of Theorem 4.8, which involves $\max_i r_id^{a_i}$, to the bounds (4.74) and (4.75) stated in terms of the learning complexity, $O\bigl(L^3\epsilon^{-4}(d^{\mathrm{lc}_{d,\chi}(\mathcal L)}+\log(L/\delta))\bigr)$.
--
--   **Formalization Note** $q_i$ is `Nat.clog d (r i)`, the least $q$ with $r_i\le d^q$; `aR` and `lcSeq` are the published definitions of $a_i$ and $\mathrm{lc}$, with arbitrary rank bounds `r`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 4.8, Eqs. (4.73)–(4.75) with (4.43)–(4.46), pp.32, 36–37

import Mathlib
import Definitions.hex_6d.hex_05.Def_AgnosticTNS_Supplement_lcSeq
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.LCB

theorem resource_le_lc {n : ℕ} (d : ℕ) (hd : 2 ≤ d) (Ls : LearningSequence n) (r : Fin Ls.L → ℕ)
    (i : Fin Ls.L) :
    r i * d ^ aR d Ls r i ≤ d ^ lcSeq d Ls r := by sorry

end AgnosticTNS.Aux.LCB
