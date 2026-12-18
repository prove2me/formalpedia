-- Prove2me | Theorems.hex_bb.hex_98.Thm_TransvCZAlmostGood_proposition_5_3
-- name    : TransvCZAlmostGood.proposition_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:50.916454+00:00
-- url     : https://prove2.me/theorems/bb98c3e5-058a-5eed-8bcf-43aa5263c220
-- title:
--   Proposition 5.3 — compatible approximate inverse on the covering space
-- statement:
--   Let $P:\tilde X\to X$ be a covering map, $X$ a finite regular cell complex, $\mathbb F_q$ of characteristic $2$, and $A_{\operatorname{sd}X,\#}$ any approximate inverse of $S_{X,\#}$. There exists an approximate inverse $A_{\operatorname{sd}\tilde X,\#}$ of $S_{\tilde X,\#}$ compatible with the covering and transfer maps:
--   $$P_\#A_{\operatorname{sd}\tilde X,\#}=A_{\operatorname{sd}X,\#}(\operatorname{sd}P)_\#,\qquad A_{\operatorname{sd}\tilde X,\#}T_{\operatorname{sd}X,\#}=T_{X,\#}A_{\operatorname{sd}X,\#}.\tag{5.16}$$
--
--   Differences from the source:
--   - reading: covering map (Definition 5.1, topological) → IsCovering: the poset characterisation (5.3)–(5.4) with the cell structure induced through P (dimension preserved); reason: the paper states the equivalence for finite cell posets with the Alexandrov topology (p. 32–33)
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 5.3, eq. (5.16), p. 34

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

namespace TransvCZAlmostGood

/-- Proposition 5.3: for a covering map `P : X̃ → X` and any approximate inverse `A_{sd X,#}` there is
an approximate inverse `A_{sd X̃,#}` compatible with the covering and transfer maps (eq. (5.16)). -/
theorem proposition_5_3 {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (hX : IsRegularCellPoset X)
    {K : Type} [Field K] [Fintype K] [CharP K 2] (P : Xt → X) (hP : IsCovering P)
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A) :
    ∃ At : (SD Xt → K) →ₗ[K] (Xt → K), IsApproxInverse At ∧ CompatibleApprox P hP.mono A At := by sorry

end TransvCZAlmostGood
