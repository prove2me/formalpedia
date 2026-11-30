-- Prove2me | Theorems.hex_ad.hex_cd.Thm_IDPDilation_prop11_idp_primal_or_dual
-- name    : IDPDilation.prop11_idp_primal_or_dual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:57.989355+00:00
-- url     : https://prove2.me/theorems/adcdc349-2565-5c1a-958c-23526fc3f6bf
-- title:
--   Bounded primal or dual treedepth: the IDP after an $(M\cdot M')$-dilation (discussion before Proposition 11)
-- statement:
--   Let $d,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M$ such that the class of all integer matrices $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$, for any $m$ and $n$, whose dual treedepth or primal treedepth is at most $d$, has the integer decomposition property after an $M$-dilation. That is, for every such $A$ and every $b\in\mathbb Z^m$, the polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0}: Ax=b\}$$
--
--   has the IDP: for every $k\ge0$, every integer point of $k$ times it is a sum of $k$ of its integer points. One can take $M$ to be the product of the dilation factor of Corollary 13 (dual treedepth) and that of Corollary 15 (primal treedepth) of [Lig26].
--
--   This is the dilation used in Proposition 11 to obtain the periodic convexity of the value functions needed by Lemma 7.
--
--   **Formalization Note** Dual treedepth at most $d$ is `DualTDLe A d Finset.univ`, and primal treedepth at most $d$ is `DualTDLe A.transpose d Finset.univ`. IDP after dilation is the platform's `IDPAfterDilation`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 17, paragraph before the proof of Proposition 11: 'Ligthart [Lig26, Corollary 13] shows that there exists a number M = 2^{O(Δ)^{2^d}} … so that the class of matrices consisting of A ∈ {−Δ,…,Δ}^{m×n} with dual treedepth at most d has the IDP after an M-dilation. Similarly, [Lig26, Corollary 15] provides a number M′ … for the matrices with primal treedepth at most d. In this way, the class of constraint matrices with coefficients bounded by Δ and dual or primal treedepth bounded by d is seen to have the IDP after an (M·M′)-dilation.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem prop11_idp_primal_or_dual (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      (IDPDilation.DualTDLe S.2.2 d Finset.univ ∨
        IDPDilation.DualTDLe S.2.2.transpose d Finset.univ)} M := by sorry

end IDPDilation
