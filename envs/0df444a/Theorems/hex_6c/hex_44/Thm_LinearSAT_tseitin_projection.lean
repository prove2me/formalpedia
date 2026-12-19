-- Prove2me | Theorems.hex_6c.hex_44.Thm_LinearSAT_tseitin_projection
-- name    : LinearSAT.tseitin_projection
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:12:36.574257+00:00
-- url     : https://prove2.me/theorems/6c445faf-0bed-57ab-bbb9-3b97ec96c362
-- title:
--   Tseitin projection with width three and at most $3s+1$ clauses
-- statement:
--   Let $s(f)$ count all nodes of an arbitrary Boolean formula $f$. Write $T(f)$ for the finite CNF with one gate per node, original variables at even indices, odd gate indices and a positive unit clause at the root. Then
--
--   $$
--   \begin{aligned}
--   &\forall v,\quad f(v)=1\iff
--    \exists w,\ (\forall i,\ w(2i)=v(i))\land w\models T(f),\\
--   &\forall c\in T(f),\quad |c|\le 3,\qquad |T(f)|\le 3s(f)+1.
--   \end{aligned}
--   $$
--
--   Here $v,w$ are total Boolean assignments on the natural numbers. The equivalence is pointwise under projection to the original variables, so it also preserves satisfiability. The size estimate counts clauses. A bound on serialized bits or construction time requires separate analysis.
-- source:
--   J. Avigad, M. J. H. Heule and W. Nawrocki, Logic and Mechanized Reasoning, CMU course notes, ch. 6. https://avigad.github.io/lamr/decision_procedures_for_propositional_logic.html#the-tseitin-transformation (§6.1). This version names every tree node and fixes a concrete clause bound.

import Definitions.hex_64.hex_9b.Def_LinearSAT_Tseitin

open AtlasA.RAM LinearSAT

theorem LinearSAT.tseitin_projection (f : BF) :
    (∀ v : Nat → Bool, f.val v = true ↔
      ∃ w : Nat → Bool, (∀ i, w (2 * i) = v i) ∧ Holds w (tseitin f)) ∧
    (∀ c ∈ tseitin f, c.card ≤ 3) ∧
    (tseitin f).card ≤ 3 * nodes f + 1 := by sorry
