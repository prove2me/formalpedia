-- Prove2me | Theorems.hex_5c.hex_02.Thm_APSCounting893_Main_image_dimension_field_extension
-- name    : APSCounting893.Main.image_dimension_field_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T07:50:23.236899+00:00
-- url     : https://prove2.me/theorems/5c02aca8-4294-5cbc-831d-ca8a3549799c
-- title:
--   Image dimension is unchanged by passing between infinite coefficient-field extensions
-- statement:
--   Let $k$ be a field and let $E$ and $L$ be infinite extension fields of $k$. For any polynomial map $F$ with coefficients in $k$,
--   $$
--   \dim\overline{F(E^n)}^{\mathrm{Zar}}=
--   \dim\overline{F(L^n)}^{\mathrm{Zar}}.
--   $$
--   The base field $k$ may be finite. This permits applying the source's generic parameter construction over a larger algebraically closed extension without altering the image dimension used by its reduction and normalization arguments. Infinitude is imposed on the fields where the image closures are taken, because the closure of the pointwise image over a finite field can have smaller dimension.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, image-dimension setup in Lemma 6.1 and base extension to an algebraic closure of the generic coefficient field in Section 6.2, printed pp. 23–24; finite coefficient fields in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.image_dimension_field_extension
    (k E L : Type) [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Infinite E] [Infinite L] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap k E) (F j))) =
      RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap k L) (F j))) := by sorry
