-- Prove2me | Theorems.hex_b5.hex_e5.Thm_PM_star4_67
-- name    : PM.star4_67
-- status  : Proved
-- author  : @AA
-- created : 2026-10-13T16:10:06.777885+00:00
-- url     : https://prove2.me/theorems/b5e56f28-1709-4c52-bf74-311b6d864075
-- title:
--   PM ✱4·67: ${\sim} ({\sim} p \supset {\sim} q) \equiv ({\sim} p \land q)$
-- statement:
--   **DRAFT** — part of an in-progress public formalization of *Principia Mathematica*; it may still change, and every change is dated in the project's [change log](https://github.com/willmcginnis/principia-mathematica-lean/blob/main/docs/EXPORT_LOG.md).
--
--   **Principia Mathematica ✱4·67**: Whitehead and Russell, *Principia Mathematica*, Vol. I (1910), Part I, Section A, p. 126. PM prints (Gutenberg #78050 transcription):
--
--   $$
--   \vdash:{\sim}({\sim}p\supset {\sim}q).\equiv.{\sim}p.q
--   $$
--
--   Formulas of PM's propositional calculus are built from propositional variables by negation ${\sim}$ and disjunction $\lor$, PM's two primitive ideas (✱1). Implication, conjunction and equivalence are PM's definitions: $p \supset q$ is ${\sim}p \lor q$ (✱1·01), $p \land q$ (PM writes $p\,.\,q$) is ${\sim}({\sim}p \lor {\sim}q)$ (✱3·01), and $p \equiv q$ is $(p \supset q) \land (q \supset p)$ (✱4·01). A *theorem of ✱1* is a formula derivable from the primitive propositions ✱1·2–✱1·6 by the rule of inference ✱1·1 (from $p$ and $p \supset q$, infer $q$).
--
--   For all formulas $p$, $q$, the formula
--
--   $$
--   {\sim} ({\sim} p \supset {\sim} q) \equiv ({\sim} p \land q)
--   $$
--
--   is a theorem of ✱1.
--
--   It is one of the propositions of ✱4 from which PM builds the propositional calculus used throughout the work.
--
--   **Formalization Note** Deep embedding of PM ✱1: formulas are the inductive type `PM.F` (variables named by strings), the theorems of ✱1 are the inductive predicate `PM.Thm`, whose constructors are ✱1·1–✱1·6, and ✱1·01, ✱3·01, ✱4·01 are reducible definitions (`F.imp`, `F.and`, `F.iff`), so PM's definitions hold by definition. The statement formula is the definition `PM.s4_67` of the bundle `PM_core_statement_formulas`. Brackets are written out in full here in place of PM's dots.
--
--   Source: [`PM.t4_67` in PM/Replay.lean](https://github.com/willmcginnis/principia-mathematica-lean/blob/2e43991fec4221198853c15ba637b6c8430cec4b/PM/Replay.lean#L377-L379) at commit 2e43991fec42.
-- source:
--   Whitehead and Russell, Principia Mathematica, Vol. I (1910), ✱4·67, p. 126; formalization: https://github.com/willmcginnis/principia-mathematica-lean/blob/2e43991fec4221198853c15ba637b6c8430cec4b/PM/Replay.lean#L377-L379

import Definitions.hex_52.hex_b2.Def_PM_core_star1_system
import Definitions.hex_f7.hex_ce.Def_PM_core_statement_formulas

open PM
open F

theorem PM.star4_67 (p : F) (q : F) : Thm (s4_67 p q) := by sorry
