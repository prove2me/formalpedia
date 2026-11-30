-- Prove2me | Theorems.hex_c5.hex_cb.Thm_PhyloCSP_theorem_3_2_i
-- name    : PhyloCSP.theorem_3_2_i
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:12.907344+00:00
-- url     : https://prove2.me/theorems/c5cbbc3d-b815-5db5-b012-8d106442cec3
-- title:
--   Theorem 3.2(i) — every tree transformation is dominated by a consistent one
-- statement:
--   This is part (i) of Theorem 3.2.
--
--   For every tree transformation $F$ there is a **consistent** tree transformation $\hat F$ (that is, $\hat F[T]{\restriction}A \overset{d}{=} \hat F[T{\restriction}A]$ for every finite tree $T$ and every nonempty leaf set $A$) such that, for every constraint language $\Pi$,
--
--   $$
--   p(\Pi,\hat F)\ \ge\ p(\Pi,F).
--   $$
--
--   Here $p(\Pi,F)=\min_{\varphi\in\Pi}p(\varphi,F)$ and $p(\varphi,F)=\inf_{T:\,T\restriction A\in\mathrm{Sat}(\varphi')}\Pr\bigl(F[T]{\restriction}A\in\mathrm{Sat}(\varphi)\bigr)$ is the guarantee of eq. (1), with $\varphi'$ the canonical relaxation. One consistent $\hat F$ serves every constraint language simultaneously.
--
--   This reduces the search for good rounding schemes to consistent transformations, whose guarantees are determined by finitely many output laws (eq. (2)).
--
--   **Formalization Note** Guarantees take values in $[0,\infty]$ as in `pLang`; consistency is `PhyloCSP.Consistent`.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Theorem 3.2(i), p.8 (PDF p.10)

import Mathlib
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_0e.hex_a0.Def_PhyloCSP_pPred

set_option autoImplicit false

open scoped ENNReal
namespace PhyloCSP

theorem theorem_3_2_i (F : TreeTransformation) :
    ∃ Fh : TreeTransformation, Consistent Fh ∧ ∀ L : ConstraintLanguage, pLang F L ≤ pLang Fh L := by sorry

end PhyloCSP
