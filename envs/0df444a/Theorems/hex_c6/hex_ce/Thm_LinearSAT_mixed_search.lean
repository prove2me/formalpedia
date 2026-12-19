-- Prove2me | Theorems.hex_c6.hex_ce.Thm_LinearSAT_mixed_search
-- name    : LinearSAT.mixed_search
-- status  : Open
-- author  : @kaoru123XD
-- created : 2026-12-19T01:21:22.054511+00:00
-- url     : https://prove2.me/theorems/c6cef199-93fd-5cd8-b068-940f10091b4e
-- title:
--   An all-input search bound in the number of mixed variables
-- statement:
--   Let $u(f)$ be the number of distinct indices occurring both positively and negatively in $f$, with sign determined by negation parity. The target is a fixed deterministic machine $M$ and a positive integer $C$ such that $M$ decides SAT correctly and its step count satisfies
--
--   $$
--   \begin{aligned}
--   t_M(x)&\le C(|x|+1) &&\text{if }x\text{ is malformed},\\
--   t_M(E(f))&\le C(|E(f)|+1)2^{u(f)} &&\text{for every formula }f .
--   \end{aligned}
--   $$
--
--   The same constants must cover both kinds of input. All parsing, equality tests on identifiers, data structures and repeated work count. This is an intermediate upper bound on the full language. A proof of the sole mission goal must remove the unbounded dependence on $u(f)$ from the time guarantee.
-- source:
--   Research target 4, a proposed algorithmic bound for this machine and encoding. Background only. J. Avigad, M. J. H. Heule and W. Nawrocki, Logic and Mechanized Reasoning, CMU course notes, ch. 6. https://avigad.github.io/lamr/decision_procedures_for_propositional_logic.html#unit-propagation-and-the-pure-literal-rule (§6.2). This formulation lifts the pure literal rule to arbitrary formulas by negation parity.

import Definitions.hex_80.hex_38.Def_LinearSAT_Search

open AtlasA AtlasA.RAM LinearSAT

theorem LinearSAT.mixed_search :
    ∃ (M : Machine) (C : Nat), 0 < C ∧
      (∀ x : Bits, ¬ WellFormed x → M.CorrectWithin SAT x (C * (x.length + 1))) ∧
      ∀ f : BF, M.CorrectWithin SAT f.enc
        (C * (f.enc.length + 1) * 2 ^ (mixed f).card) := by sorry
