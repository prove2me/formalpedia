-- Prove2me | Theorems.hex_c9.hex_ca.Thm_MayersUSQC_mod_bad_code_mass
-- name    : MayersUSQC.mod_bad_code_mass
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:01:32.443968+00:00
-- url     : https://prove2.me/theorems/c9cafe9e-ebad-52b1-9a87-d20d09fb410e
-- title:
--   Lemma 7 — Probability of insufficient code distance after validation
-- statement:
--   In Mayers’s modified protocol, bound the probability that validation succeeds on the two code and size constraints but the chosen privacy matrix has insufficient distance. Assume $\delta,\epsilon,\tau>0$ and $0<p_T\le 1$. For every code rule and admissible Eve–Bob measurement family, show that
--
--   $$\Pr[\mathcal X'_2\land\mathcal X_3\land d_W(F,K)<2d_+(\epsilon)]\le 2^{-\tau n_E^{\min}}.$$
--
--   Here distance failure means that some binary row combination using a nonzero coefficient vector on the rows of $K$ has weight below the threshold. This convention also covers a key of length zero. The probability is the joint law of the view and key.
--
--   Sum over the final outcome before applying the random-matrix estimate. The prescribed measurement marginal then removes the dependence on $K$. At fixed earlier data, apply Lemma 4 with the entropy threshold supplied by $\mathcal X'_2$, and use $n_E\ge n_E^{\min}$ from $\mathcal X_3$.
-- source:
--   Dominic Mayers, Unconditional Security in Quantum Cryptography, https://arxiv.org/abs/quant-ph/9802025, J. ACM 48(3), proof of Lemma 7, pp. 388–389, equations (32)–(33).

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified

namespace MayersUSQC

theorem mod_bad_code_mass (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N)
    {J : Type} [Fintype J] (A : EveBobAttack N rule J) :
    probEvent (modLaw P rule A) (fun x =>
      X2' P rule x.1.1.1.toPub ∧ X3 P rule x.1.1.1.toPub ∧
      ¬ dWGe (rule.F x.1.1.1.toPub) x.1.1.2.2 (2 * (dPlus P P.ε x.1.1.1.toPub : ℝ))) ≤
    (2 : ℝ) ^ (-(P.τ * P.nEmin)) := by sorry

end MayersUSQC
