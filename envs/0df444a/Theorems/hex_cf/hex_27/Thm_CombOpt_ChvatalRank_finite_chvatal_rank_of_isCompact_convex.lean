-- Prove2me | Theorems.hex_cf.hex_27.Thm_CombOpt_ChvatalRank_finite_chvatal_rank_of_isCompact_convex
-- name    : CombOpt.ChvatalRank.finite_chvatal_rank_of_isCompact_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:29:14.685233+00:00
-- url     : https://prove2.me/theorems/cf27df8b-bbda-42cf-a5c0-f18afc076281
-- title:
--   Finite Chvátal rank of compact convex sets
-- statement:
--   This is a generalization of Theorem 6.35 (finite Chvátal rank) from rational polytopes to arbitrary compact convex sets.
--
--   Let $P\subseteq\mathbb R^n$ be compact and convex. Write $P'$ for the Gomory–Chvátal closure of $P$, that is, the set of points of $P$ satisfying every inequality $c^Tx\le\lfloor d\rfloor$ with $c\in\mathbb Z^n$ and $P\subseteq\{x: c^Tx\le d\}$. Let $P^{(0)}=P$ and $P^{(i)}=(P^{(i-1)})'$, and let $P_I=\operatorname{conv}(P\cap\mathbb Z^n)$ be the integer hull. Then there is $k\in\mathbb N$ with
--
--   $$P^{(k)}=P_I.$$
--
--   No rationality or polyhedrality assumption is needed: $P_I$ is the convex hull of the finitely many integral points of $P$, and such a hull always has a description by inequalities with integral normal vectors. The rational-polytope case is `CombOpt.ChvatalRank.finite_chvatal_rank`.
--
--   **Formalization Note** The closure and the iterates are the mission's definitions `chvatalClosure`/`chvatalIter`, which are defined for arbitrary sets.
-- source:
--   Generalization of Cook, Cunningham, Pulleyblank & Schrijver, Combinatorial Optimization (Wiley, 1998), Theorem 6.35, p. 234; bounded case going back to Chvátal, Edmonds polytopes and a hierarchy of combinatorial problems, Discrete Math. 4 (1973) 305–337. The compact-convex form is what the proof of finite_chvatal_rank on this platform establishes.

import Mathlib
import Definitions.hex_14.hex_54.Def_CombOpt_ChvatalRank_chvatalIter
import Definitions.hex_1f.hex_09.Def_CombOpt_ChvatalRank_integerHull

open Matrix

namespace CombOpt.ChvatalRank

theorem finite_chvatal_rank_of_isCompact_convex {n : ℕ} {P : Set (Fin n → ℝ)} (hc : IsCompact P)
    (hv : Convex ℝ P) : ∃ k : ℕ, chvatalIter P k = integerHull P := by sorry

end CombOpt.ChvatalRank
