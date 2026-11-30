-- Prove2me | Theorems.hex_95.hex_6c.Thm_AgnosticTNS_Aux_T410_ttn_dimension_bounds
-- name    : AgnosticTNS.Aux.T410.ttn_dimension_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:22:33.010155+00:00
-- url     : https://prove2.me/theorems/956ccb96-5945-57f2-8758-6152dfda2168
-- title:
--   $\chi d^{1+b\kappa}\le(d\chi)^{\max\{2,\Delta\}}$ and $\le(d\chi)^\Delta$ for $n\ge3$, (4.82), (4.84)–(4.85)
-- statement:
--   These are the simplifications (4.82), (4.84) and (4.85) of the copy bounds in Theorems 4.9 and 4.10 of Caro–McHugh–Strelchuk (sequential MPS learner and TTN state tomography).
--
--   Let $d\ge2$, $\chi\ge1$, $\kappa=\max\{1,\lceil\log_d\chi\rceil\}$, let $T$ be a tree on $n$ vertices with maximum degree $\Delta=\Delta(T)$, and let $b$ be the maximum number of children after rooting $T$ at a leaf (the leaf branching of Corollary 5.1; $b=0$ when $T$ has no leaf). Then:
--
--   1. (4.82) $\chi d^{\kappa+1}\le d^2\chi^2$, since $d^\kappa\le d\chi$;
--   2. (4.84) $\chi d^{1+b\kappa}\le(d\chi)^{\max\{2,\Delta\}}$;
--   3. (4.85) if $n\ge3$, then $\chi d^{1+b\kappa}\le(d\chi)^{\Delta}$.
--
--   Consequently the copy bound (4.83) of the TTN learner is $O\bigl(\frac{n^3}{\epsilon^4}((d\chi)^{\Delta}+\log(n/\delta))\bigr)$ for $n\ge3$, which is (4.86).
--
--   **Formalization Note** $b$ is the platform definition `AgnosticTNS.leafBranching`. The proof imports `AgnosticTNS.Aux.LB.leafBranching_succ_le_maxDegree` ($b+1\le\Delta$ for $n\ge3$) and `AgnosticTNS.Aux.A7.path_leafBranching_eq_one` ($b=1$ for $n=2$).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 4.9 Eq. (4.82) and Theorem 4.10 Eqs. (4.83)-(4.86), p.38

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching
open Classical
open AgnosticTNS

namespace AgnosticTNS.Aux.T410

theorem ttn_dimension_bounds (n d χ : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hd : 2 ≤ d) (hχ : 1 ≤ χ) :
    χ * d ^ (max 1 (Nat.clog d χ) + 1) ≤ d ^ 2 * χ ^ 2 ∧
    χ * d ^ (1 + leafBranching T * max 1 (Nat.clog d χ)) ≤ (d * χ) ^ max 2 T.maxDegree ∧
    (3 ≤ n → χ * d ^ (1 + leafBranching T * max 1 (Nat.clog d χ)) ≤ (d * χ) ^ T.maxDegree) := by sorry

end AgnosticTNS.Aux.T410
