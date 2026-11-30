-- Prove2me | Theorems.hex_50.hex_d2.Thm_ForgetAlt_lemma_3_1_paths
-- name    : ForgetAlt.lemma_3_1_paths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:03:50.018717+00:00
-- url     : https://prove2.me/theorems/50d28a04-f4e1-5922-a366-73ccf2721a54
-- title:
--   Lemma 3.1 (first part): different classes iff disjoint paths to sinks
-- statement:
--   Let $K$ be a finite DAG and let $y\neq z$ be two vertices. Then
--
--   $$\mathrm{cl}_K(y)\neq\mathrm{cl}_K(z)$$
--
--   if and only if $K$ has two vertex-disjoint directed paths, one from $y$ and one from $z$, each ending at a sink of $K$ (the two sinks are then distinct).
--
--   This is the structural half of Lemma 3.1 without the running-time clause. It characterises when a bridge admits a double path, and it is used for Lemma 3.13 and for the crossable edges of Section 3.4.
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Lemma 3.1, printed p.16 (PDF p.17), first sentence

import Mathlib
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom

namespace ForgetAlt

theorem lemma_3_1_paths (W : Type) [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) (y z : W) (hyz : y ≠ z) :
    cl adj y ≠ cl adj z ↔
      ∃ P Q : List W, IsPathToSink adj y P ∧ IsPathToSink adj z Q ∧ List.Disjoint P Q := by sorry

end ForgetAlt
