-- Prove2me | Theorems.hex_d3.hex_05.Thm_IDPDilation_idp_union
-- name    : IDPDilation.idp_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:17.220123+00:00
-- url     : https://prove2.me/theorems/d3054f41-9656-5f57-8d1f-e09045a019b7
-- title:
--   IDP after dilation is preserved under unions of matrix classes, with the product dilation (proof of Proposition 11)
-- statement:
--   Let $\mathcal A_1$ and $\mathcal A_2$ be classes of integer constraint matrices, and let $M,M'\ge1$. Suppose $\mathcal A_1$ has the integer decomposition property after an $M$-dilation and $\mathcal A_2$ has it after an $M'$-dilation. That is, for every $A\in\mathcal A_1$ (resp. $\mathcal A_2$) and every integral $b$, the polyhedron $\{x\ge0:Ax=Mb\}$ (resp. $\{x\ge0:Ax=M'b\}$) has the IDP. Then the union $\mathcal A_1\cup\mathcal A_2$ has the IDP after an $(M\cdot M')$-dilation:
--
--   $$\{x\in\mathbb R^n_{\ge0}:Ax=MM'b\}\ \text{has the IDP for all }A\in\mathcal A_1\cup\mathcal A_2,\ b\in\mathbb Z^m .$$
--
--   The underlying fact is that the IDP after an $N$-dilation implies the IDP after every $cN$-dilation, $c\ge1$. In the source this justifies a single dilation factor for constraint matrices whose primal or dual treedepth is bounded, which is the period needed to apply the framework (Lemma 7) in Proposition 11.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 17, paragraph before the proof of Proposition 11: the dual-treedepth class has the IDP after an M-dilation [Lig26, Cor. 13], the primal-treedepth class after an M'-dilation [Lig26, Cor. 15], 'In this way, the class of constraint matrices with coefficients bounded by Δ and dual or primal treedepth bounded by d is seen to have the IDP after an (M·M')-dilation.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem idp_union (cls₁ cls₂ : MatrixClass) (M M' : ℕ) (hM : 0 < M) (hM' : 0 < M')
    (h₁ : IDPAfterDilation cls₁ M) (h₂ : IDPAfterDilation cls₂ M') :
    IDPAfterDilation (cls₁ ∪ cls₂) (M * M') := by sorry

end IDPDilation
