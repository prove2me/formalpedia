-- Prove2me | Theorems.hex_ba.hex_c7.Thm_MixedCloning_Optimal_ssyt_branching
-- name    : MixedCloning.Optimal.ssyt_branching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:52:01.558449+00:00
-- url     : https://prove2.me/theorems/bac7240d-d4d9-5f01-a97b-637049c38d0c
-- title:
--   Branching rule for semistandard tableaux
-- statement:
--   For every Young diagram $\lambda$ and $d\ge0$,
--
--   $$s_\lambda(1^{d+1})=\sum_{\lambda'\preceq\lambda,\ \ell(\lambda')\le d} s_{\lambda'}(1^{d}),$$
--
--   where $\lambda'\preceq\lambda$ means that $\lambda'$ interlaces $\lambda$: $\lambda_{i+1}\le\lambda'_i\le\lambda_i$ for all $i$, and $s_\lambda(1^d)$ counts semistandard tableaux of shape $\lambda$ with entries in $\{1,\dots,d\}$. The bijection removes the cells containing the largest entry $d+1$, which form a horizontal strip.
--
--   This is the dimension count behind $\sum_{\lambda'}\Pi_{\lambda'\subseteq\lambda}=I_\lambda$ in Section 3.4.1.
--
--   **Formalization Note** The interlacing diagrams are `branches d L`.
-- source:
--   Grinko–Fanizza–Scharnhorst–Spilecki, Optimal cloning of mixed states (STOC 2027 #243), Section 2.4 (Schur–Weyl duality, Eq. (2)–(5)) and Section 3.4.1; Section 3.4.1, p. 22.

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem ssyt_branching (d : ℕ) (L : YoungDiagram) :
    schurCount L (d+1) = ∑ M ∈ branches d L, schurCount M d := by sorry

end MixedCloning.Optimal
