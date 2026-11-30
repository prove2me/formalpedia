-- Prove2me | Theorems.hex_53.hex_12.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound_gen
-- name    : PinwheelDensity.ExactRange.Cover.chunk_sound_gen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:16:35.326057+00:00
-- url     : https://prove2.me/theorems/5312d2ba-65d8-4422-b03d-bf16b7c9826b
-- title:
--   Soundness of dominance-box coverage trees for any property implied by schedulability
-- statement:
--   Let $S$ be any property of rational period vectors that holds for every RatSchedulable vector. Let $\mathcal D$ be a density or potential domain of dimension $n$, and let $\mathcal W$ be a binary tree of certificate entries, each a cyclic word with a list of upper bounds, such that every word passes the gap test (`btOK`). Let $H_1,\dots,H_r$ be regions that are $S$-covered: for every $d\in\mathcal D\cap H_j$ the vector $(1/d_1,\dots,1/d_n)$ has property $S$. If a coverage tree $T$ is valid for a region $R$ (`checkTree`), then $R$ is $S$-covered as well:
--
--   $$
--   \forall d\in\mathcal D\cap R:\quad S(1/d_1,\dots,1/d_n).
--   $$
--
--   This generalizes the chunk soundness theorem from schedulability to any weaker property $S$. The main use is $S(r)=$ "if the densities of $r$ satisfy an additional linear constraint, then $r$ is schedulable". The holes of a tree may then be discharged by certificates for a different domain that contains the intersection of $\mathcal D$ with the additional constraint. This lets one certify intersections of two domains, such as the potential domain intersected with the half-maximum density bound obtained after one fold.
--
--   **Formalization Note** The theorem has the same shape as `chunk_sound`, with `RatSchedulable` replaced by the predicate `S` and the extra hypothesis `hS`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 domination by finite families of periodic schedules, Lemma 6; Arisan (mission paper 387), Appendix C, Proposition C.3 (split trees) and Lemma C.1 (gap criterion)

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem chunk_sound_gen (S : List ℚ → Prop) (hS : ∀ r, RatSchedulable r → S r) (D : Dom) (bt : BT)
    (hbt : btOK bt = true) (holes : List Region) (hholes : ∀ H ∈ holes, Covered S D H) (T : CTree)
    (R : Region) (h : checkTree D bt holes T R = true) : Covered S D R := by sorry

end PinwheelDensity.ExactRange.Cover
