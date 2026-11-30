-- Prove2me | Theorems.hex_b7.hex_57.Thm_FoundationsML_MultiClass_decision_tree_entropy_tangent_values
-- name    : FoundationsML.MultiClass.decision_tree_entropy_tangent_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:34:24.889987+00:00
-- url     : https://prove2.me/theorems/b7570b69-736d-521b-a9e2-77cae5ad4f31
-- title:
--   Closed forms of the entropy tangent values $F(q,\tau\delta)$ and $F(q,-(1-\tau)\delta)$ (Kearns–Mansour Lemma 12, Eqs. (60)–(70))
-- statement:
--   These are the closed-form expressions (60)–(70) in the proof of Lemma 12 in the Appendix of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 15. Lemma 12 is used for Lemma 4 with the entropy criterion. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** Let $H(x)=-x\log x-(1-x)\log(1-x)$ be the (natural-logarithm) binary entropy, with derivative $H'(x)=\log(1-x)-\log x$. For a shift $\Delta$, let
--   $$F(q,\Delta)=H(q-\Delta)+\Delta\,H'(q-\Delta)$$
--   be the tangent line to $H$ at $q-\Delta$, evaluated at $q$ (Eq. (64)). Let $q\in(0,1)$, $\tau\in(0,1)$ and $\gamma\ge0$, and set
--   $$\delta=\frac{\gamma q(1-q)}{\tau(1-\tau)}.$$
--   Assume $1-\gamma(1-q)/(1-\tau)>0$ and $1-\gamma q/\tau>0$, so that all the points involved lie in $(0,1)$.
--
--   **Statement.**
--
--   1. Eq. (68):
--   $$F(q,\tau\delta)=H(q)-q\log\Big(1-\frac{\gamma(1-q)}{1-\tau}\Big)-(1-q)\log\Big(1+\frac{\gamma q}{1-\tau}\Big).$$
--   2. Eq. (70):
--   $$F\big(q,-(1-\tau)\delta\big)=H(q)-q\log\Big(1+\frac{\gamma(1-q)}{\tau}\Big)-(1-q)\log\Big(1-\frac{\gamma q}{\tau}\Big).$$
--
--   These expressions reduce the comparison of the two tangent-line values, whose sign is the sign of $\partial\Delta_H/\partial\tau$ by Eq. (18), to comparing explicit logarithms.
--
--   **Formalization Note.** Eq. (69) of the source prints the coefficient of $H'$ as $\tau\delta$. By the definition (64) of $F$, the correct coefficient is $-(1-\tau)\delta$, and that is what Eq. (70) actually computes and what is stated here.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 15, Appendix, proof of Lemma 12, Eqs. (60)-(70). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_tangent_values (γ q τ δ : ℝ) (hγ : 0 ≤ γ) (hq0 : 0 < q) (hq1 : q < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ : δ = γ * q * (1 - q) / (τ * (1 - τ)))
    (ha : 0 < 1 - γ * (1 - q) / (1 - τ)) (hb : 0 < 1 - γ * q / τ) :
    (-(q - τ * δ) * Real.log (q - τ * δ) - (1 - (q - τ * δ)) * Real.log (1 - (q - τ * δ)) +
        τ * δ * (Real.log (1 - (q - τ * δ)) - Real.log (q - τ * δ)) =
      (-q * Real.log q - (1 - q) * Real.log (1 - q)) -
        q * Real.log (1 - γ * (1 - q) / (1 - τ)) - (1 - q) * Real.log (1 + γ * q / (1 - τ))) ∧
    (-(q + (1 - τ) * δ) * Real.log (q + (1 - τ) * δ) -
          (1 - (q + (1 - τ) * δ)) * Real.log (1 - (q + (1 - τ) * δ)) -
        (1 - τ) * δ * (Real.log (1 - (q + (1 - τ) * δ)) - Real.log (q + (1 - τ) * δ)) =
      (-q * Real.log q - (1 - q) * Real.log (1 - q)) -
        q * Real.log (1 + γ * (1 - q) / τ) - (1 - q) * Real.log (1 - γ * q / τ)) := by sorry

end FoundationsML.MultiClass
