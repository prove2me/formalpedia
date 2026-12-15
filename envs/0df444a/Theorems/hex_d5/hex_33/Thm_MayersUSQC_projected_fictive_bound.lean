-- Prove2me | Theorems.hex_d5.hex_33.Thm_MayersUSQC_projected_fictive_bound
-- name    : MayersUSQC.projected_fictive_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:01:39.692848+00:00
-- url     : https://prove2.me/theorems/d533b2e9-2f76-587f-bb07-a33d7a8cb30b
-- title:
--   Lemma 6 — Comparing the projected trace sum with the fictive test
-- statement:
--   In the modified protocol fix a code rule and an arbitrary Eve–Bob attack. Assume $\delta,\varepsilon>0$ and $0<p_T\le1$. Let $S$ be any finite set of positive-probability views that pass the test and have $n_\Omega\ge n_\Omega^{\min}$. For each such view take the far projection $Q_v=\Pi_0[E,d_+(\varepsilon)]$ and the unnormalized conditional state $R_v=p(c{:}q)\rho_{c\mid q}$. Write $M_v$ for the measurement effect. Prove the comparison
--   $$\sum_{v\in S}\operatorname{Re}\operatorname{Tr}(M_v Q_v R_v Q_v)
--   \le \mathbb E\!\left[\mathbf 1_{\{|D|\ge n_\Omega^{\min}\}}\,B(D,e)\right].$$
--
--   The expectation uses three independent uniform binary strings of length $N$, namely the fictive basis $\tilde b$, the input $x$ and the basis agreement mask $z$. Given $\tilde b,x$, sample the announced outcome $h$ by measuring $\Psi(x,\tilde b)$ with the first marginal of the attack. Let $D$ be the detected positions with $z_i=1$, and let $e_i=x_i-h_i$ modulo two there. Independently place each position in $D$ in $T$ with probability $p_T$ and otherwise in $E$. The conditional probability $B(D,e)$ is
--   $$\Pr\!\left[d_T<\delta p_T|D|,\quad d_E\ge(\delta+\varepsilon)(1-p_T)|D|\right],$$
--   where $d_T,d_E$ count errors in the two sets.
--
--   This is the comparison in the proof of Lemma 6 before applying the classical tail estimate. It averages over the agreement mask and permits a subset of the contributing views by nonnegativity. Restricting to positive-probability views excludes records that cannot arise in the protocol.
-- source:
--   Dominic Mayers, Unconditional Security in Quantum Cryptography, https://arxiv.org/abs/quant-ph/9802025, J. ACM 48(3), proof of Lemma 6, pp. 385–387, equations (27)–(30) and the projected trace inequality immediately before Proposition 5.

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

open Classical Matrix in
theorem projected_fictive_bound (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (S : Finset (ModView N rule J))
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega) :
    (∑ v ∈ S, let q := v.1.1
              let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
              (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re) ≤
    ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) := by sorry

end MayersUSQC
