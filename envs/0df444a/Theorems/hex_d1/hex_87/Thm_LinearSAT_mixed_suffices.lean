-- Prove2me | Theorems.hex_d1.hex_87.Thm_LinearSAT_mixed_suffices
-- name    : LinearSAT.mixed_suffices
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:19:34.867049+00:00
-- url     : https://prove2.me/theorems/d1873e78-26f5-59e8-befc-bf80cc3211c1
-- title:
--   Fixing pure variables preserves satisfiability of arbitrary formulas
-- statement:
--   For any formula $f$, collect indices occurring under even and odd negation parity in $P_f$ and $N_f$. Let $U(f)=P_f\cap N_f$. For a total Boolean assignment $v$, let $v_f^*$ agree with $v$ on $U(f)$, be true on $P_f\setminus U(f)$ and false elsewhere. Then
--
--   $$
--   (\exists v,\ f(v)=1)\iff(\exists v,\ f(v_f^*)=1).
--   $$
--
--   All pure variables can be fixed simultaneously, even with nested negations. This exposes the remaining choices using a parameter defined for every input tree, including trees without variables.
-- source:
--   J. Avigad, M. J. H. Heule and W. Nawrocki, Logic and Mechanized Reasoning, CMU course notes, ch. 6. https://avigad.github.io/lamr/decision_procedures_for_propositional_logic.html#unit-propagation-and-the-pure-literal-rule (§6.2). This formulation lifts the pure literal rule to arbitrary formulas by negation parity.

import Definitions.hex_80.hex_38.Def_LinearSAT_Search

open AtlasA.RAM LinearSAT

theorem LinearSAT.mixed_suffices (f : BF) :
    Satisfiable f ↔ ∃ v : Nat → Bool, f.val (preferred f v) = true := by sorry
