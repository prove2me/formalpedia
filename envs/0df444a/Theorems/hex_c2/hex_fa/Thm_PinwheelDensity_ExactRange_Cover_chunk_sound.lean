-- Prove2me | Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
-- name    : PinwheelDensity.ExactRange.Cover.chunk_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:57.970247+00:00
-- url     : https://prove2.me/theorems/c2fa0175-fc67-5740-9e7b-7fce18f6f893
-- title:
--   Soundness of dominance-box coverage trees
-- statement:
--   Let $\mathcal D$ be a density or potential domain of dimension $n$, and let $\mathcal W$ be a finite binary tree of certificate entries, each a cyclic word $w$ with a list of upper bounds $(b_1,\dots,b_n)$, such that every word passes the gap test (`btOK`). Let $H_1,\dots,H_r$ be regions, each *covered*: every $d\in\mathcal D\cap H_j$ has a schedulable period vector $(1/d_1,\dots,1/d_n)$. If a coverage tree $T$ is valid for a region $R$ (`checkTree`), then $R$ is covered as well:
--
--   $$
--   \forall d\in\mathcal D\cap R:\quad (1/d_1,\dots,1/d_n)\ \text{is RatSchedulable}.
--   $$
--
--   This is the soundness of the dominance-box method. A word passing the gap test (Lemma C.1 of the source) serves every density vector in its box, by the periodic schedule $t\mapsto w[t\bmod|w|]$. Empty leaves miss the domain. Split nodes partition their region. Box leaves lie inside a certified box once the ordering $d_1\ge\dots\ge d_n$ and the sum constraint of the domain are used.
--
--   The theorem turns a computation that `decide +kernel` can check into a covering statement, so finite families of schedules can prove schedulability on whole density domains.
-- source:
--   Arisan, mission paper 387 (Kawamura’s conjecture for small minimum period), Appendix C, Lemma C.1 (gap test) and Lemma A.2–A.3; Fujiwara–Gutowski–Ouchi–Wolff 2026, Section 3 (density domains, dominance boxes, Lemma 8 monotonicity)

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem chunk_sound (D : Dom) (bt : BT) (hbt : btOK bt = true) (holes : List Region)
    (hholes : ∀ H ∈ holes, Covered RatSchedulable D H) (T : CTree) (R : Region)
    (h : checkTree D bt holes T R = true) : Covered RatSchedulable D R := by sorry

end PinwheelDensity.ExactRange.Cover
