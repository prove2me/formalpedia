-- Prove2me | Theorems.hex_c3.hex_8e.Thm_ProperEqExtensive_L54_clf_system
-- name    : ProperEqExtensive.L54.clf_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:15:19.016709+00:00
-- url     : https://prove2.me/theorems/c38e7d2c-9626-507c-ab51-6851a9e13bb4
-- title:
--   Lemma 5.4 step 3: system (4) as a CLF system $[h]^+\circ(Ax-b)\le 0$
-- statement:
--   This is step 3 of the proof of Lemma 5.4: an $\epsilon$-sequentially proper best response is the solution set of a conditional linear feasibility (CLF) system, in the sense of Definition 5.1, with radius $R=1$.
--
--   Let $(\Sigma,\mathcal J)$ be a tree-form decision problem with $d=|\Sigma|$ sequences and sequence-form polytope $X$. Let $u\in\mathbb R^\Sigma$, with $u^*[\sigma]$ the best utility of a strategy playing to $\sigma$ (system (3)), and let $\epsilon\in\mathbb R$. For $x\in\mathbb R^\Sigma$ the following are equivalent:
--   1. $x\in[-1,1]^\Sigma$, $x\in X$, $x[\sigma]\ge(\epsilon/2)^d$ for all $\sigma$, and for all pairs $\sigma,\sigma'$
--   $$[\,u^*[\sigma']-u^*[\sigma]\,]^+\cdot\bigl(x[\sigma]-\epsilon\,x[\sigma']\bigr)\le 0;$$
--   2. $x$ satisfies system (4): $x\in X$, $x\ge(\epsilon/2)^d\mathbf 1$, and $x[\sigma]\le\epsilon\,x[\sigma']$ whenever $u^*[\sigma]<u^*[\sigma']$.
--
--   In statement 1, the constraints of $X$ and the floor are unconditional rows of the CLF gate ($h_i=1$). The proper-best-response rows have the gate input $h_{\sigma\sigma'}=u^*[\sigma']-u^*[\sigma]$, computed by the circuit in step 2. Since $X\subseteq[0,1]^\Sigma$, the radius $R=1$ loses no solutions. This is the CLF gate that, by Theorem 5.2, the circuit $\tilde F$ of Lemma 5.4 uses to compute $x'_i$.
--
--   **Formalization Note** $[t]^+$ is `max t 0`. Statement 2 is `T.IsSeqProperBRFloor u ε x`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.4, step 3 (p. 14, PDF p. 16), with Definition 5.1 (CLF gate, eq. (7), p. 13) and system (4) (p. 10).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L54

open ProperEqExtensive

theorem clf_system (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) :
    ((∀ σ, x σ ∈ Set.Icc (-1 : ℝ) 1) ∧ x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
      ∀ σ σ', max (T.ustar u σ' - T.ustar u σ) 0 * (x σ - ε * x σ') ≤ 0) ↔
    T.IsSeqProperBRFloor u ε x := by sorry

end ProperEqExtensive.L54
