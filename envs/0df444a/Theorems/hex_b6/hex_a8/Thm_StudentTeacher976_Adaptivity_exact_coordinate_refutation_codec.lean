-- Prove2me | Theorems.hex_b6.hex_a8.Thm_StudentTeacher976_Adaptivity_exact_coordinate_refutation_codec
-- name    : StudentTeacher976.Adaptivity.exact_coordinate_refutation_codec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:37:14.291681+00:00
-- url     : https://prove2.me/theorems/b6a84923-e742-5cb7-b5c2-7d3dde82e095
-- title:
--   A uniform exact-width coordinate and witness refutation codec
-- statement:
--   Fix a polynomial $c$ with nonnegative integer coefficients. There is one pure polynomial-time word program $E$ that encodes a raw coordinate refutation from a structured argument consisting of a word $x$, a unary coordinate $j$, and a payload word $w$.
--
--   For every such structured argument, including out-of-range coordinates and oversized payloads, the encoded reply has exactly
--
--   $$|E(\langle x,1^j,w\rangle)|=|x|+c(|x|).$$
--
--   If the coordinate and payload satisfy
--
--   $$0\le j\le|x|,\qquad |w|\le c(|x|),$$
--
--   then reading the raw coordinate and the first $|w|$ bits after the coordinate region recovers the supplied data:
--
--   $$\operatorname{rawIndex}\bigl(x,E(\langle x,1^j,w\rangle)\bigr)=j,$$
--
--   $$\operatorname{take}_{|w|}\!\left(\operatorname{drop}_{|x|} E(\langle x,1^j,w\rangle)\right)=w.$$
--
--   The coordinate region has $|x|$ bits and consists of $j$ ones followed by zeros on the stated domain. The remaining region has $c(|x|)$ bits and contains the payload followed by zeros. Outside the domain, the encoder clamps the coordinate and truncates the payload while retaining the exact output width. Its program is polynomial time on every raw input string, including malformed tuple arguments.
--
--   This is the constructive exact-width coordinate/witness encoding used for the canonical refutation predicate in §3.1. It includes empty inputs, coordinate zero, and zero-length payloads. It makes no claim that an arbitrary faithful presentation uses this codec or permits its replies to be computed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned STOC2027 submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp19–20: coordinate-and-witness counterexamples to the auxiliary witness-tuple relation; Definition1.1 p6, polynomial refutation lengths. Derived native serialization interface for the mission exact-width convention |x|+b_W(|x|), with explicit polynomial-time encoder and coordinate/payload inverse equations.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.exact_coordinate_refutation_codec (c : Polynomial ℕ) :
    ∃ E : Word→Word,ComputableTidilyInPolyTime E encBits encBits ∧
      (∀ (x : Word) (j : ℕ) (w : Word),
        (E (tup [x,List.replicate j true,w])).length=x.length+c.eval x.length) ∧
      ∀ (x : Word) (j : ℕ) (w : Word),j ≤ x.length → w.length ≤ c.eval x.length →
        rawIndex x (E (tup [x,List.replicate j true,w]))=j ∧
        ((E (tup [x,List.replicate j true,w])).drop x.length).take w.length=w := by sorry
