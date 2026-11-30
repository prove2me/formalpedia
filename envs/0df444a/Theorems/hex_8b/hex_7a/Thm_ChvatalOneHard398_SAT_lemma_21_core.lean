-- Prove2me | Theorems.hex_8b.hex_7a.Thm_ChvatalOneHard398_SAT_lemma_21_core
-- name    : ChvatalOneHard398.SAT.lemma_21_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:33.265875+00:00
-- url     : https://prove2.me/theorems/8b7a3cfc-588a-5430-b3e0-b5bcfb3c6239
-- title:
--   Lemma 21 (without the running time) — properties of the residue formulation
-- statement:
--   Let $X=X(p,h,H,D,t)$ be the residue formulation of Section 5.3, with residue outputs giving $c(x)=(c_1(x),\dots,c_m(x))$, $c_i(x)=\sum_{l<h}2^l x_{\rho_{i,l}}$, and let $V_i(x)=\sum_{j,a}\iota_j a\,x_{i,j,a}$, where $\Pi=p_1\cdots p_s$ and $d\equiv Ht\pmod D$. Then:
--
--   1. for every $x\in X$ and every $i$, $c_i(x)=V_i(x)-\Pi\,\kappa_i(x)$ and $0\le c_i(x)\le 2^h-1$;
--   2. there are integral linear functions $\zeta_1,\dots,\zeta_{m'}$ with $(Hc(x)-d)/D=(\zeta_1(x),\dots,\zeta_{m'}(x))$ for every $x\in X$;
--   3. the integral vectors of $X$ correspond one-to-one to the vectors $c\in\{0,\dots,2^h-1\}^m$ with $c-t\in\Lambda^\perp_D(H)$;
--   4. $X$ is the exact-one system of a well-formed family of sets of at most $\max\{9,p_{\max}\}$ literals, and it has at most $6m(\sum_jp_j)(\lfloor\log_2\Pi\rfloor+2)+6m'mh(\lfloor\log_2 D\rfloor+2)$ functional constraints.
--
--   This is Lemma 21 without its running-time clause.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Lemma 21, p. 23

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding

namespace ChvatalOneHard398.SAT
open scoped BigOperators

theorem lemma_21_core (a : Params) (ha : a.Valid) :
      (∀ x ∈ residuePoly a, ∀ i,
        residueC a x i = residueV a x i - (a.prod : ℝ)*evalLinear ((residueSystem a).kappa[i.val]!) x ∧
        0 ≤ residueC a x i ∧ residueC a x i ≤ (2 : ℝ)^a.h-1) ∧
      (∃ zeta : Fin a.r → IntLinear, ∀ x ∈ residuePoly a, ∀ r,
        ((∑ i, (a.H r i : ℝ)*residueC a x i) - a.d r)/(a.D : ℝ) = evalLinear (zeta r) x) ∧
      Nonempty (integralPoints (residuePoly a) ≃ residueCandidates a) ∧
      residuePoly a = exactOne (functionalExact (residueSystem a).model) ∧
      (functionalExact (residueSystem a).model).WellFormed ∧
      (∀ T ∈ (functionalExact (residueSystem a).model).clauses, T.card ≤ max 9 a.pmax) ∧
      (residueSystem a).model.gates.length ≤ gateBound a := by sorry

end ChvatalOneHard398.SAT
