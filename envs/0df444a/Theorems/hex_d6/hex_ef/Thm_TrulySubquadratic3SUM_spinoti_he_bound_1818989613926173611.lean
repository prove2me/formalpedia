-- Prove2me | Theorems.hex_d6.hex_ef.Thm_TrulySubquadratic3SUM_spinoti_he_bound_1818989613926173611
-- name    : TrulySubquadratic3SUM.spinoti_he_bound_1818989613926173611
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:28:08.423485+00:00
-- url     : https://prove2.me/theorems/d6ef49a8-f9f6-5407-a594-7a68b999d5bb
-- title:
--   3SUM in $O(n^{1.818989613926173611})$ word-RAM steps
-- statement:
--   For every fixed $\kappa\in\mathbb N$, there exist a finite deterministic word-RAM program $P$, a natural constant $b$, and a step-bound function $T$ that work for every input size $n$ and every word width $W\ge b(\operatorname{Nat.log2}(n)+1)$. On integers $x_0,\ldots,x_{n-1}$ with $|x_i|\le n^\kappa$, the program halts within $T(n)$ steps and accepts exactly when there are pairwise distinct indices $i,j,k$ with $x_i+x_j+x_k=0$.
--
--   For the rational exponent $r=1.818989613926173611$, the bound is the foundation definition `EndStatement.BigO T r`: there is a natural constant $K$ such that $T(n)^{r.\mathrm{den}}\le K n^{r.\mathrm{num}.\mathrm{toNat}}$ for every $n\ge2$. For nonnegative $r$, this is $T(n)=O(n^r)$. Repeated values at distinct positions are allowed; no witness triple is required, and inputs with $n<3$ must be rejected.
--
--   Use the foundation mission’s existing definitions without restating them.
-- source:
--   https://arxiv.org/abs/2610.06783v1; Theorem 22, second bound using Corollary 26; https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean#L88-L97; EndStatement.Theorem_22_3SUM.

import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubquadratic3SUM.spinoti_he_bound_1818989613926173611 :
    EndStatement.ThreeSum.SolvedInTime 1.818989613926173611 := by sorry
