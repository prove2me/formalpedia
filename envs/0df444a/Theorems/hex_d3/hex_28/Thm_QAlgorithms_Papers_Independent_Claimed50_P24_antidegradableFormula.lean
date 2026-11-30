-- Prove2me | Theorems.hex_d3.hex_28.Thm_QAlgorithms_Papers_Independent_Claimed50_P24_antidegradableFormula
-- name    : QAlgorithms.Papers.Independent.Claimed50.P24.antidegradableFormula
-- status  : Proved
-- author  : @Goku
-- created : 2026-10-20T11:41:40.556953+00:00
-- url     : https://prove2.me/theorems/d328de20-8cab-41f6-8acf-5be82d755271
-- title:
--   Antidegradability reduces the formula to the pure-ensemble HSW quantity
-- statement:
--   Let $\mathcal N:A'\to B$ be a channel on finite nonzero quantum registers, with one fixed isometric dilation $U:A'\to B\otimes E$. The complementary channel is $\mathcal N^c(\rho)=\operatorname{Tr}_B U\rho U^\dagger$. All entropies use base-two logarithms and $0\log 0=0$.
--
--   For any finite classical alphabets $X,Y$, probability distribution $p_{XY}$, and normalized density matrices $\rho_{xy}^{A'}$, write $\sigma^{XYBE}=\sum_{x,y}p_{XY}(x,y)|x,y\rangle\langle x,y|\otimes U\rho_{xy}U^\dagger$. Pure conditional states are allowed. A single-label ensemble is written $\{p_X(x),\rho_x\}$.
--
--   For fixed $\lambda,\mu\ge0$, define the attained one-use optimum
--   $$
--   P_{\lambda,\mu}(\mathcal N)=\max_\sigma\bigl\{I(XY;B)_\sigma+\lambda[I(Y;B|X)_\sigma-I(Y;E|X)_\sigma]+\mu[I(XY;B)_\sigma-I(Y;E|X)_\sigma]\bigr\}.
--   $$
--
--   Assume antidegradability: there is a CPTP map $\mathcal T:E\to B$ with $\mathcal T\circ\mathcal N^c=\mathcal N$. Then
--   $$
--   P_{\lambda,\mu}(\mathcal N)=(1+\mu)\max_{\{p_X,\psi_x\}}I(X;B),\qquad \|\psi_x\|=1.
--   $$
--   The pure-ensemble maximum and the dynamic maximum are attained. No degradability hypothesis is imposed. This supplies the trivial supporting regime for antidegradable channels.
-- source:
--   Public and private resource trade-offs for a quantum channel, arXiv:1005.3818v3, PDF p. 14, Lemma 5

import Definitions.hex_dc.hex_5e.Def_QAlgorithms_Papers_Independent_Claimed50_P24

noncomputable section

open scoped Matrix ComplexConjugate

namespace QAlgorithms.Papers.Independent.Claimed50.P24

open QAlgorithms.Papers.Independent.Information100.P67
  (IsIsometry receiverChannel complementaryChannel erasureDilation)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I B E J D F : Type}

variable [Fintype I] [Fintype B] [Fintype E] [Fintype J] [Fintype D] [Fintype F]

variable [DecidableEq I] [DecidableEq B] [DecidableEq E]

variable [DecidableEq J] [DecidableEq D] [DecidableEq F]

variable [Nonempty I] [Nonempty B] [Nonempty E]

variable [Nonempty J] [Nonempty D] [Nonempty F]

/-- Lemma 5, PDF p.14: antidegradable simplification, with an attained pure-ensemble HSW maximum. -/
theorem antidegradableFormula (V : Dilation I B E) (hV : PhysicalDilation V)
    (hAnti : Antidegradable V) (lam mu : ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    ∃ c : ℝ, IsGreatest (pureSingleValues (infoXB V)) c ∧
      IsGreatest (values (dynamicObjective V lam mu)) ((1 + mu) * c) := by sorry

end QAlgorithms.Papers.Independent.Claimed50.P24

end
