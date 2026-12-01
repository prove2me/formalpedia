-- Prove2me | Theorems.hex_c1.hex_07.Thm_APSCounting893_Main_field_zero_fiber_cardinality
-- name    : APSCounting893.Main.field_zero_fiber_cardinality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:37:20.046006+00:00
-- url     : https://prove2.me/theorems/c107722b-9ee1-5e02-9af9-8b042ebcf342
-- title:
--   The actual normalization zero fiber has at most d^n points in every characteristic
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic, and let $F:K^n\to K^{n+1}$ be a reduced map with coordinate degrees at most $d$ and image closure $Y$ of dimension $n$. Suppose the prescribed shear projection $\pi_c(y)_i=y_i-c_iy_{n+1}$ is a finite normalization of $Y$. Its actual zero fiber is finite and satisfies
--   $$
--   |Y\cap\pi_c^{-1}(0)|\le d^n.
--   $$
--   This is the zero-fiber degree bound associated with the bounded hypersurface relation and normalization of Lemma 3.15. It controls the number of hyperplanes excluded when choosing the separating linear form in Section 5, uniformly in the characteristic.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 3.15 and Remark 3.16, printed p. 15, and the finite zero fiber and separating hyperplanes in Section 5, printed pp. 20–21. The stated cardinality bound is the consequence of the source bounded hypersurface relation restricted to the normalization fiber line. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_zero_fiber_cardinality
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (c : Affine K F.n)
    (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ S : Finset (Affine K (F.n+1)),
      (S : Set _) = FieldGeometry.zeroFiber F c ∧ S.card ≤ F.d ^ F.n := by sorry
