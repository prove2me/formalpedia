-- Prove2me | Theorems.hex_b0.hex_96.Thm_APSCounting893_Main_field_effective_exceptional_locus
-- name    : APSCounting893.Main.field_effective_exceptional_locus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:26:27.208518+00:00
-- url     : https://prove2.me/theorems/b096fadf-892f-577b-96f7-9d26f115ca37
-- title:
--   Exceptional-locus degree and finite family in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed of arbitrary characteristic. Let $F:K^n\to K^{n+1}$ have coordinate degrees at most $d\ge2$, with $n\ge1$ and image closure $Y$ of dimension $n$. Fix a prescribed finite surjective linear normalization $\pi_c:Y\to K^n$. There exists a nonempty relatively open set $U\subset Y$ contained in the actual image of $F$, such that $F$ is finite over $U$ and
--   $$
--   \deg(Y\setminus U)\le n d^{2n}.
--   $$
--   Here degree is the projective degree defined by the filtered coordinate-ring Hilbert polynomial. This is the effective exceptional-locus conclusion of Proposition 4.1 and retains the actual polynomial map and image closure.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.1 and Proposition 4.1, printed p. 16, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The open set is defined by nonvanishing of the product of leading coefficients of the Perron relations.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_effective_exceptional_locus (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K)
    (c : Affine K F.n) (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ U : Set (Affine K (F.n + 1)), FieldGeometry.GoodOpen F U ∧
      projectiveDegree (imageClosure F.F \ U) ≤ F.n * F.d ^ (2 * F.n) := by sorry
