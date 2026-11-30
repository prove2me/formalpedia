-- Prove2me | Theorems.hex_4d.hex_dc.Thm_APSCounting893_Main_large_finite_field_extension
-- name    : APSCounting893.Main.large_finite_field_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:22:56.157751+00:00
-- url     : https://prove2.me/theorems/4ddcecb1-1c68-5ebc-8a6a-192e03beeb7e
-- title:
--   A compatible finite sampling field of logarithmic extension degree
-- statement:
--   Let K be any finite field of prime characteristic p, and let B be any natural size bound. Write $\ell(B)$ for the length of the binary expansion of B, with $\ell(0)=0$, and put $e=\ell(B)+1$. The actual compatible field extension $L=\operatorname{Extension}(K,p,e)$ satisfies
--   $$
--   |L|>B,\qquad [L:K]=e,
--   $$
--   and the coefficient map $K\to L$ is injective.
--
--   Thus an extension of degree at most the binary length of the required sampling bound plus one supplies a field large enough for the generic-parameter grid, uniformly in the characteristic and the starting finite field. This is the algebraic size-and-compatibility assertion; no deterministic or randomized construction-time claim is made here.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13 and its proof, printed pp. 15–16 (PDF pp. 17–18), compatible finite-field extensions larger than a requested bound. https://arxiv.org/pdf/2602.17904. Used by Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, sampling generic parameters in a sufficiently large finite extension. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the algebraic cardinality/degree component, with the explicit safe choice e=binary-length(B)+1; it does not assert the source’s Las Vegas algorithmic construction bound.

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Data.Nat.Size
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.large_finite_field_extension (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (B : ℕ) :
    B<Nat.card (FiniteField.Extension K p (B.bits.length+1)) ∧
      Module.finrank K (FiniteField.Extension K p (B.bits.length+1))=B.bits.length+1 ∧
      Function.Injective (algebraMap K (FiniteField.Extension K p (B.bits.length+1))) := by sorry
