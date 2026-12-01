-- Prove2me | Theorems.hex_c9.hex_3d.Thm_APSCounting893_Main_field_dominant_graph_components
-- name    : APSCounting893.Main.field_dominant_graph_components
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:34.523198+00:00
-- url     : https://prove2.me/theorems/c93d1e75-d32f-5c74-9712-8055cc22ca96
-- title:
--   Dominance and finite function fields for every closed graph-line component
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic. Let $F:K^n\to K^{n+1}$ be a reduced polynomial map with $n\ge1$ and image closure $Y$ of dimension $n$. Fix a finite surjective prescribed normalization $\pi:Y\to K^n$ and a nonempty relatively open set $U\subset Y$ contained in the actual image, over which $F$ is finite. Write
--   $$
--   \beta=\pi\circ F,\qquad
--   V=K^n\setminus\pi(Y\setminus U).
--   $$
--   Choose $\alpha\ne0$ such that the line $L=K\alpha$ meets $V$, and set
--   $$
--   D=\overline{\beta^{-1}(L\cap V)}.
--   $$
--   For every irreducible component $W$ of this actual closure,
--   $$
--   \overline{\beta(W)}=L,\qquad [K(W):K(t)]<\infty.
--   $$
--   The function-field structure preserves the coefficient field and identifies the actual function $\beta_i$ with $\alpha_i t$. Via the graph isomorphism this is Proposition 4.2, including every component and the closure bar. No separability assumption is made.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Proposition 4.2 and its proof, printed p. 17, with the component argument of Lemma 3.9 and the positive-characteristic extension in Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The graph is identified with the input affine space, and its closure is retained explicitly.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_dominant_graph_components
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K)
    (D : FieldGeometry.LineData F) (W : Set (Affine K F.n))
    (hW : AffineComponent (FieldGeometry.closedGraphCurve F D.c D.alpha D.U) W) :
    RSCapacity.zClosure (evaluate (FieldGeometry.betaPolynomials F D.c) '' W) =
      affineLine 0 D.alpha ∧ FieldGeometry.FiniteLineFunctionField F D W := by sorry
