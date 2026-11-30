-- Prove2me | Theorems.hex_52.hex_90.Thm_PM_star2_04_comm
-- name    : PM.star2_04_comm
-- status  : Proved
-- author  : @AA
-- created : 2026-10-13T16:07:46.062955+00:00
-- url     : https://prove2.me/theorems/529082f2-136b-4388-81d9-1576a13aac97
-- title:
--   PM ✱2·04 (Comm): $(p \supset (q \supset r)) \supset (q \supset (p \supset r))$
-- statement:
--   **DRAFT** — part of an in-progress public formalization of *Principia Mathematica*; it may still change, and every change is dated in the project's [change log](https://github.com/willmcginnis/principia-mathematica-lean/blob/main/docs/EXPORT_LOG.md).
--
--   **Principia Mathematica ✱2·04 (Comm)**: Whitehead and Russell, *Principia Mathematica*, Vol. I (1910), Part I, Section A, p. 104. PM prints (Gutenberg #78050 transcription):
--
--   $$
--   \vdash \colon\ldotp p . \supset . q \supset r \colon \supset \colon q . \supset . p \supset r
--   $$
--
--   Formulas of PM's propositional calculus are built from propositional variables by negation ${\sim}$ and disjunction $\lor$, PM's two primitive ideas (✱1). Implication, conjunction and equivalence are PM's definitions: $p \supset q$ is ${\sim}p \lor q$ (✱1·01), $p \land q$ (PM writes $p\,.\,q$) is ${\sim}({\sim}p \lor {\sim}q)$ (✱3·01), and $p \equiv q$ is $(p \supset q) \land (q \supset p)$ (✱4·01). A *theorem of ✱1* is a formula derivable from the primitive propositions ✱1·2–✱1·6 by the rule of inference ✱1·1 (from $p$ and $p \supset q$, infer $q$).
--
--   For all formulas $p$, $q$, $r$, the formula
--
--   $$
--   (p \supset (q \supset r)) \supset (q \supset (p \supset r))
--   $$
--
--   is a theorem of ✱1.
--
--   PM refers to this proposition by the name **Comm** (Vol. I, *Alphabetical list of propositions referred to by names*), and cites it by that name in later proofs.
--
--   **Formalization Note** Deep embedding of PM ✱1: formulas are the inductive type `PM.F` (variables named by strings), the theorems of ✱1 are the inductive predicate `PM.Thm`, whose constructors are ✱1·1–✱1·6, and ✱1·01, ✱3·01, ✱4·01 are reducible definitions (`F.imp`, `F.and`, `F.iff`), so PM's definitions hold by definition. The statement formula is the definition `PM.s2_04` of the bundle `PM_core_statement_formulas`. Brackets are written out in full here in place of PM's dots.
--
--   Lean/Mathlib counterpart: [`flip`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Init/Core.lean#L65) (Lean core v4.33.1; specialized from `Sort` to `Prop`). It states the same law for Lean's own propositions, connective for connective.
--
--   Source: [`PM.t2_04` in PM/Replay.lean](https://github.com/willmcginnis/principia-mathematica-lean/blob/2e43991fec4221198853c15ba637b6c8430cec4b/PM/Replay.lean#L17-L19) at commit 2e43991fec42.
-- source:
--   Whitehead and Russell, Principia Mathematica, Vol. I (1910), ✱2·04, p. 104; formalization: https://github.com/willmcginnis/principia-mathematica-lean/blob/2e43991fec4221198853c15ba637b6c8430cec4b/PM/Replay.lean#L17-L19

import Definitions.hex_52.hex_b2.Def_PM_core_star1_system
import Definitions.hex_f7.hex_ce.Def_PM_core_statement_formulas

open PM
open F

theorem PM.star2_04_comm (p : F) (q : F) (r : F) : Thm (s2_04 p q r) := by sorry
