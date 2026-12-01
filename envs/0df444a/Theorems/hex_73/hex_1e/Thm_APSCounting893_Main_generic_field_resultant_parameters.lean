-- Prove2me | Theorems.hex_73.hex_1e.Thm_APSCounting893_Main_generic_field_resultant_parameters
-- name    : APSCounting893.Main.generic_field_resultant_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:24:23.024724+00:00
-- url     : https://prove2.me/theorems/731e9cd5-ea95-4279-a921-681efef39441
-- title:
--   Good algebraically independent resultant parameters in arbitrary characteristic
-- statement:
--   Let $k$ be a countable field and $K$ an uncountable algebraically closed extension, in any characteristic. For every reduced map $F:K^n\to K^{n+1}$ there exist a finite shear normalization, a good finite open family and nonzero line direction satisfying Sections 4.1–4.2, together with a linear form $\ell_\lambda$ separating the actual zero fiber and the origin, such that the complete tuple
--   $$
--   (\lambda,\alpha,c)
--   $$
--   is algebraically independent over $k$.
--
--   The large extension is a proof device for the independent-indeterminate construction of Section 6.2. It imposes no characteristic lower bound or computational operation in that extension. The geometric data retain the actual image closure, actual normalization zero fiber and actual good-line hypothesis.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, generic normalization in Lemma 3.15, printed p. 15, good finite open family and line choice in Propositions 4.1–4.2, printed pp. 16–17, separating-form choice in Section 5, printed pp. 20–21, and independent-indeterminate construction in Section 6.2, printed p. 24, together with Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The uncountable extension is a sufficient ambient field in which to realize the generic choices.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.generic_field_resultant_parameters
    (k K : Type) [Field k] [Countable k] [Field K] [Uncountable K]
    [IsAlgClosed K] [Algebra k K] (F : FieldGeometry.ReducedMap K) :
    ∃ (D : FieldGeometry.LineData F) (lam : Affine K (F.n+1)),
      Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
        (FieldGeometry.zeroFiber F D.c ∪ {0}) ∧
      AlgebraicIndependent k (Sum.elim lam (Sum.elim D.alpha D.c)) := by sorry
