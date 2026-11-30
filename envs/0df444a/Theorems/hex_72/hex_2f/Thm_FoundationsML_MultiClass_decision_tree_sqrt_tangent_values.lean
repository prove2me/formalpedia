-- Prove2me | Theorems.hex_72.hex_2f.Thm_FoundationsML_MultiClass_decision_tree_sqrt_tangent_values
-- name    : FoundationsML.MultiClass.decision_tree_sqrt_tangent_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:48:17.843645+00:00
-- url     : https://prove2.me/theorems/722f3ac5-e503-51a2-be54-23bf8387ac4d
-- title:
--   Tangent values for $G(q)=2\sqrt{q(1-q)}$ (Kearns–Mansour Lemma 13, Eqs. (85)–(101))
-- statement:
--   These are the computations (85)–(101) in the proof of Lemma 13 in the Appendix of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), pp. 16–17, for the criterion $G(q)=2\sqrt{q(1-q)}$. Lemma 13 is used for Lemma 4. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** For $G(x)=2\sqrt{x(1-x)}$ we have $G'(x)=(1-2x)/\sqrt{x(1-x)}$ on $(0,1)$. Let
--   $$F(q,\Delta)=G(q-\Delta)+\Delta\,G'(q-\Delta)$$
--   be the tangent line to $G$ at $q-\Delta$, evaluated at $q$ (Eq. (84)).
--
--   **Statement.**
--
--   1. Eqs. (85)–(88). If $0<q-\Delta<1$, then
--   $$F(q,\Delta)=\frac{2q(1-q+\Delta)-\Delta}{\sqrt{(q-\Delta)(1-q+\Delta)}}.$$
--   2. Eq. (95). Let $\gamma\ge0$, $q\in(0,1)$, $\tau\in(0,1)$ with $1-\gamma(1-q)/(1-\tau)>0$, and let $\Delta=\tau\delta=\gamma q(1-q)/(1-\tau)$. Then
--   $$F(q,\tau\delta)=\frac{2\sqrt{q(1-q)}\Big(1+\frac{\gamma q}{1-\tau}-\frac{\gamma}{2(1-\tau)}\Big)}{\sqrt{\Big(1-\frac{\gamma(1-q)}{1-\tau}\Big)\Big(1+\frac{\gamma q}{1-\tau}\Big)}}.$$
--   Equivalently, this is (96) after dividing by $G(q)=2\sqrt{q(1-q)}$.
--   3. Eqs. (99)–(101). For $0<\gamma<1/5$,
--   $$\frac{1-\frac56\gamma}{\sqrt{1-\frac53\gamma}}<\frac{1+\frac54\gamma}{\sqrt{1+\frac52\gamma}}.$$
--   This is the comparison of the limits (97) and (98) as $q\to0$, at $\tau=0.4$.
--
--   **Formalization Note.** The derivative $G'$ is written out explicitly. Part 3 is stated for the source's range $\gamma<0.2$, where (101) is equivalent to $\gamma<1/5$.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, pp. 16-17, Appendix, proof of Lemma 13, Eqs. (84)-(101). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_sqrt_tangent_values :
    (∀ q Δ : ℝ, 0 < q - Δ → q - Δ < 1 →
      2 * Real.sqrt ((q - Δ) * (1 - (q - Δ))) +
          Δ * ((1 - 2 * (q - Δ)) / Real.sqrt ((q - Δ) * (1 - (q - Δ)))) =
        (2 * q * (1 - q + Δ) - Δ) / Real.sqrt ((q - Δ) * (1 - q + Δ))) ∧
    (∀ γ q τ : ℝ, 0 ≤ γ → 0 < q → q < 1 → 0 < τ → τ < 1 → 0 < 1 - γ * (1 - q) / (1 - τ) →
      2 * Real.sqrt ((q - γ * q * (1 - q) / (1 - τ)) * (1 - (q - γ * q * (1 - q) / (1 - τ)))) +
          γ * q * (1 - q) / (1 - τ) * ((1 - 2 * (q - γ * q * (1 - q) / (1 - τ))) /
            Real.sqrt ((q - γ * q * (1 - q) / (1 - τ)) * (1 - (q - γ * q * (1 - q) / (1 - τ))))) =
        2 * Real.sqrt (q * (1 - q)) * (1 + γ * q / (1 - τ) - γ / (2 * (1 - τ))) /
          Real.sqrt ((1 - γ * (1 - q) / (1 - τ)) * (1 + γ * q / (1 - τ)))) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 / 5 →
      (1 - 5 / 6 * γ) / Real.sqrt (1 - 5 / 3 * γ) < (1 + 5 / 4 * γ) / Real.sqrt (1 + 5 / 2 * γ)) := by sorry

end FoundationsML.MultiClass
