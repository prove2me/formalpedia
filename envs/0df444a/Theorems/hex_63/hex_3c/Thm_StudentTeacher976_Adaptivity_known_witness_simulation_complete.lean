-- Prove2me | Theorems.hex_63.hex_3c.Thm_StudentTeacher976_Adaptivity_known_witness_simulation_complete
-- name    : StudentTeacher976.Adaptivity.known_witness_simulation_complete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:35.294394+00:00
-- url     : https://prove2.me/theorems/633c4d59-7326-50df-a449-70a1f1b0da61
-- title:
--   Algorithm1: witness recovery for an omitted word
-- statement:
--   Fix a witness presentation $W$ of a language $L$, an input-word length $n$, a tuple width and round count $k$, and a query count $q$. Let $X$ be a $k$-tuple of $n$-bit words, containing a positive word $x$. Let $f$ satisfy the tuple-student shape conditions, and suppose its source normalization wins within $k$ rounds against every legal full history.
--
--   Assume the actual fixed least-witness teacher trace never selects a coordinate containing $x$. Let $d$ be a dictionary containing the least valid witness of every word in $X$ different from $x$. Then the published known-witness recognizer succeeds:
--
--   $$
--   \operatorname{Rec}_W(f,q,X,x,d;k,0,[])=\mathrm{true}.
--   $$
--
--   The recognizer checks the first occurrence of $x$ in $X$; the omitted-word assumption excludes all coordinates containing $x$. Distinctness of tuple entries is not needed for this operational lemma. No computability hypothesis on $f$ or global hardness condition is required.
--
--   This is the completeness step of Algorithm1: the witnesses of the other input words suffice to recover a valid witness for the omitted word along this good execution. Applied to the ordered input of a good pair, it supplies the successful simulation used by the advice-cover decision algorithm. The dictionary's least-witness condition and the complete universal-history winning premise are explicit.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 fixed teacher and good pairs; p21 Algorithm1 lines2–3 and the completeness argument immediately preceding it. Operational recognition lemma with all shape, winning, omission and least-dictionary conditions explicit.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer

theorem StudentTeacher976.Adaptivity.known_witness_simulation_complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (hX : TupleShape n k X) (hx : x ∈ X) (hpos : ∃ w, ValidWitness W x w)
     (hshape : TupleStudentShape W n k q f) (hwin : TupleStudentWins W n k q (normalize W f))
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x)
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) :
     recognizes W f q X x wit k 0 []=true := by sorry
