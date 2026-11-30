-- Prove2me | Theorems.hex_52.hex_63.Thm_StudentTeacher976_Adaptivity_known_witness_recognizer_locality
-- name    : StudentTeacher976.Adaptivity.known_witness_recognizer_locality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:27:45.290058+00:00
-- url     : https://prove2.me/theorems/5263a8d3-9593-5f87-ba6b-74e5496fc2da
-- title:
--   The known-witness recognizer reads only non-target input witness values
-- statement:
--   Let $W$ be a witness presentation, $f$ any tuple student, $q$ a query count, $X$ an input tuple and $x$ the omitted target. Suppose supplied witness families $w_0,w_1$ agree on every word of $X$ different from $x$. For every remaining budget $b$, starting round $t$, and preceding reply trace $Z$,
--
--   $$\operatorname{Recognizes}_{W,f,q}(X,x,w_0;b,t,Z)=\operatorname{Recognizes}_{W,f,q}(X,x,w_1;b,t,Z).$$
--
--   The known-witness recognizer therefore depends only on the restriction of its witness family to the non-target words in its current input tuple. No validity of the supplied words, positivity, shape, winning or uniformity assumption is needed for this equality of executions' output bits. This makes precise why the advice simulation needs witness entries only for the finite known set.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, the known set and its supplied witnesses in Algorithm1 and the polynomial-size advice construction. Operational locality of the published recognizes routine under changes outside the known non-target words.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceRecognizer (recognizes)

theorem StudentTeacher976.Adaptivity.known_witness_recognizer_locality {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit0 wit1 : Word → Word)
    (h : ∀ a∈X,a≠x → wit0 a=wit1 a)
    (budget t : ℕ) (Z : List TupleReply) :
    recognizes W f q X x wit0 budget t Z=recognizes W f q X x wit1 budget t Z := by sorry
