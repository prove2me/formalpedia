-- Prove2me | Theorems.hex_a3.hex_7a.Thm_ForgetAlt_Postdom_root_split
-- name    : ForgetAlt.Postdom.root_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:04.793255+00:00
-- url     : https://prove2.me/theorems/a37a36c5-7a7b-5506-b15b-426175a9e46e
-- title:
--   Property (C2): a non-sink root has out-neighbours in two classes
-- statement:
--   Let $K$ be a finite DAG and let $x$ be the root of its own postdominator class, $\mathrm{cl}_K(x)=x$. If $x$ is not a sink, then $x$ has two out-neighbours $y,y'$ with
--
--   $$\mathrm{cl}_K(y)\neq\mathrm{cl}_K(y').$$
--
--   This is property (C2) of the paper: otherwise the root of the common class of all out-neighbours would postdominate $x$.
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Section 3.1.2, property (C2), printed p.16 (PDF p.17)

import Mathlib
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom

namespace ForgetAlt.Postdom

theorem root_split {W : Type} [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) (hx : ForgetAlt.cl adj x = x)
    (hns : ¬ ForgetAlt.IsSink adj x) :
    ∃ y y', adj x y ∧ adj x y' ∧ ForgetAlt.cl adj y ≠ ForgetAlt.cl adj y' := by sorry

end ForgetAlt.Postdom
