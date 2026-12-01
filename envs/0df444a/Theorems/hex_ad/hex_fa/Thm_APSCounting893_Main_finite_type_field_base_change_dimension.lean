-- Prove2me | Theorems.hex_ad.hex_fa.Thm_APSCounting893_Main_finite_type_field_base_change_dimension
-- name    : APSCounting893.Main.finite_type_field_base_change_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:59:52.13744+00:00
-- url     : https://prove2.me/theorems/adfa7a70-c107-56f5-93f4-b4e132375ad0
-- title:
--   Field extension preserves the actual Krull dimension of a finite-type algebra
-- statement:
--   Let $k\subseteq E$ be any field extension and let $S$ be a nonzero finitely generated commutative $k$-algebra. Then
--   $$
--   \dim(E\otimes_k S)=\dim S.
--   $$
--   Both sides are Krull dimensions of the actual rings. No domain, reducedness, algebraic-closure, or separability condition is imposed on S or on the extension. This supports passage between coefficient extensions and the geometric generic fiber in the positive-characteristic APS argument.
-- source:
--   Stacks Project, Lemma 10.116.5, https://stacks.math.columbia.edu/tag/00P3 (Section 10.116, field-extension invariance of dimension; Noether normalization and flat base change). Used in the generic-fiber computation of Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, first bullet, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Mathlib
set_option autoImplicit false
open scoped TensorProduct
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.finite_type_field_base_change_dimension (k E S : Type)
    [Field k] [Field E] [Algebra k E] [CommRing S] [Nontrivial S]
    [Algebra k S] [Algebra.FiniteType k S] :
    ringKrullDim (E ⊗[k] S)=ringKrullDim S := by sorry
