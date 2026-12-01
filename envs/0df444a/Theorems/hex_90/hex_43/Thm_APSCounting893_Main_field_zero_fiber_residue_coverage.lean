-- Prove2me | Theorems.hex_90.hex_43.Thm_APSCounting893_Main_field_zero_fiber_residue_coverage
-- name    : APSCounting893.Main.field_zero_fiber_residue_coverage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:50:43.210464+00:00
-- url     : https://prove2.me/theorems/904388e5-e097-5607-ae53-0e051a6b084f
-- title:
--   Both directions of zero-fiber residue coverage in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed of arbitrary characteristic and let $E=\overline{K((t))}$ carry fixed extended valuation and residue data. Let $F:K^n\to K^{n+1}$ and the prescribed normalization, finite open family, and line direction $\alpha$ satisfy the hypotheses of Sections 4.1–4.2. Write $\beta=\pi\circ F$ and
--   $$
--   Y_0=\overline{F(K^n)}\cap\pi^{-1}(0).
--   $$
--   Every $x\in E^n$ with $\beta(x)=\alpha t$ has integral output coordinates $F(x)$, and their residue vector lies in $Y_0$. Conversely, every $y\in Y_0$ is the residue of the output of such a solution:
--   $$
--   Y_0=\{\operatorname{res}F(x):x\in E^n,\ \beta(x)=\alpha t\}.
--   $$
--   The formal conclusion retains simultaneous valuation-ring representatives for every output coordinate in both directions. Input coordinates may have poles. This is the full two-sided residue coverage of Proposition 4.5 in the algebraic Laurent closure required by Remark 6.7, without separability or finite Puiseux-ramification assumptions.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Sections 4.1–4.2 and Proposition 4.5, printed pp. 17–18, together with Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The graph is identified with the input variables, with actual outputs retained explicitly.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_zero_fiber_residue_coverage
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F) :
    (∀ x : Fin F.n → AlgebraicLaurentField K,
      (∀ j, eval₂Hom (LaurentValuationData.constantEmbedding K) x
        (FieldGeometry.betaPolynomials F D.c j) =
        LaurentValuationData.constantEmbedding K (D.alpha j) * V.parameter.val) →
      ∃ w : Fin (F.n+1) → V.ring,
        (∀ j, (w j).val = eval₂Hom (LaurentValuationData.constantEmbedding K) x (F.F j)) ∧
        (fun j => V.residue (w j)) ∈ FieldGeometry.zeroFiber F D.c) ∧
    (∀ y ∈ FieldGeometry.zeroFiber F D.c,
      ∃ (x : Fin F.n → AlgebraicLaurentField K) (w : Fin (F.n+1) → V.ring),
        (∀ j, eval₂Hom (LaurentValuationData.constantEmbedding K) x
          (FieldGeometry.betaPolynomials F D.c j) =
          LaurentValuationData.constantEmbedding K (D.alpha j) * V.parameter.val) ∧
        (∀ j, (w j).val = eval₂Hom (LaurentValuationData.constantEmbedding K) x (F.F j)) ∧
        (fun j => V.residue (w j)) = y) := by sorry
