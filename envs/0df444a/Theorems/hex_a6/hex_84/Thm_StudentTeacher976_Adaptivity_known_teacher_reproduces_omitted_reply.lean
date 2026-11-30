-- Prove2me | Theorems.hex_a6.hex_84.Thm_StudentTeacher976_Adaptivity_known_teacher_reproduces_omitted_reply
-- name    : StudentTeacher976.Adaptivity.known_teacher_reproduces_omitted_reply
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:20.209952+00:00
-- url     : https://prove2.me/theorems/a6843af4-4372-5f61-880d-0f9f2b7db0bd
-- title:
--   Stored least witnesses reproduce each fixed-teacher reply omitting the target
-- statement:
--   Let $W$ be a witness presentation, $X$ any finite input list, and $x$ a target word. Let a dictionary function $d$ agree with the lexicographically least valid witness of every input word different from $x$:
--
--   $$
--   \forall a\in X,\quad a\ne x\Longrightarrow
--   \operatorname{leastWitness}_W(a)=\operatorname{some}(d(a)).
--   $$
--
--   Fix any candidate batch $B$. Suppose the source's fixed teacher returns an actual reply $z$ and the input word at the addressed coordinate is different from $x$. Then the known-witness teacher used in Algorithm1 returns exactly the same reply:
--
--   $$
--   \operatorname{Teacher}_W(X,B)=\operatorname{some}(z),\quad X_{z.1}\ne x
--   \quad\Longrightarrow\quad
--   \operatorname{KnownTeacher}_{W,X,x,d}(B)=\operatorname{some}(z).
--   $$
--
--   Equality covers the index, selected witness and every filler coordinate. No common input length, candidate shape, winning condition, computational restriction or hardness premise is required. The dictionary agreement is with the fixed teacher's least witnesses, not merely with arbitrary valid witnesses.
--
--   This is the single-step replay fact behind Algorithm1 line2 on p.21: when the fixed teacher omits the target, the stored witnesses for the other words reproduce its actual replies. Along a good-pair run the same fact applies at every preceding step.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 fixed teacher and good-pair definition; p21 Algorithm1 advice specification and line2, simulation using the stored least witnesses of the auxiliary set. Exact one-step reply agreement, including coordinate, witness and fillers.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceSemantic (knownTeacher)

theorem StudentTeacher976.Adaptivity.known_teacher_reproduces_omitted_reply {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (x : Word) (wit : Word → Word)
    (batch : List (List Word)) (z : TupleReply)
    (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a))
    (hreply : teacher W X batch = some z) (homit : X.getD z.1 [] ≠ x) :
    knownTeacher W X x wit batch = some z := by sorry
