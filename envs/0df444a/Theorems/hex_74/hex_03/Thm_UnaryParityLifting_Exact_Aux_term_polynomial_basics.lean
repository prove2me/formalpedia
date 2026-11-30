-- Prove2me | Theorems.hex_74.hex_03.Thm_UnaryParityLifting_Exact_Aux_term_polynomial_basics
-- name    : UnaryParityLifting.Exact.Aux.term_polynomial_basics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:21.777971+00:00
-- url     : https://prove2.me/theorems/7403f8c9-a9d8-54fb-8b0c-0f8005b60ce1
-- title:
--   Term polynomials are multilinear $0/1$ indicators
-- statement:
--   Let $t$ be a term (a consistent conjunction of literals) on the variables $V$, written $t(x)=\prod_{i\in P}x_i\prod_{j\in M}(1-x_j)$ with $P\cap M=\emptyset$, of degree $|P|+|M|$ (Section 2.2, p.6). Then
--
--   1. its polynomial is multilinear;
--   2. its total degree is at most $|P|+|M|$;
--   3. on the Boolean cube it is the indicator of the subcube where all its literals hold: $t(x)=1$ if $x_i=1$ for $i\in P$ and $x_j=0$ for $j\in M$, and $t(x)=0$ otherwise.
--
--   These basic facts are used whenever a conical junta is evaluated or compared formally (Sections 2.2 and 4).
--
--   **Formalization Note** A term is a map $V\to\mathrm{Option\,Bool}$; `some true` is the literal $x_v$, `some false` is $1-x_v$, `none` means absent.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.6, Section 2.2 (definition of terms)

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

namespace UnaryParityLifting.Exact.Aux

theorem term_polynomial_basics {V : Type*} [Fintype V] [DecidableEq V] (t : Term V) :
    Multilinear (termPolynomial t) ∧ (termPolynomial t).totalDegree ≤ termDegree t ∧
    ∀ x : V → Bool, termValue t x = if (∀ v b, t v = some b → x v = b) then 1 else 0 := by sorry

end UnaryParityLifting.Exact.Aux
