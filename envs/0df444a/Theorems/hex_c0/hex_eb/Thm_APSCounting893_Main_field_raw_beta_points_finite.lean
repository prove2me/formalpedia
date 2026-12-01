-- Prove2me | Theorems.hex_c0.hex_eb.Thm_APSCounting893_Main_field_raw_beta_points_finite
-- name    : APSCounting893.Main.field_raw_beta_points_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:52:00.362236+00:00
-- url     : https://prove2.me/theorems/c0ebe0b7-3c87-505a-bc6c-db54139322a9
-- title:
--   Finiteness of the actual generic line fiber over arbitrary extension fields
-- statement:
--   Let $K$ be algebraically closed of arbitrary characteristic. Let $F:K^n\to K^{n+1}$ be a reduced polynomial map and let $\pi$, $U$, and $\alpha$ satisfy the normalization and finite-family hypotheses of Sections 4.1–4.2. Put $\beta=\pi\circ F$. For every field extension $L/K$ and every $t\in L$ transcendental over $K$, the actual set
--   $$
--   \{x\in L^n:\beta(x)=\alpha t\}
--   $$
--   is finite. This is the finite generic-fiber conclusion for the line equations (4.1), with the output graph coordinates determined uniquely by $F(x)$. It applies to the actual algebraic Laurent closure and does not assume separability.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Proposition 4.2 and the paragraph following equations (4.1), printed p. 17, together with Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is finiteness of the generic line-system solutions over arbitrary extension fields.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_raw_beta_points_finite
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (L : Type) [Field L] [Algebra K L] (t : L) (ht : Transcendental K t) :
    {x : Affine L F.n | ∀ j,
      MvPolynomial.eval₂ (algebraMap K L) x (FieldGeometry.betaPolynomials F D.c j) =
        algebraMap K L (D.alpha j) * t}.Finite := by sorry
