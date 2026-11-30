-- Prove2me | Theorems.hex_80.hex_0a.Thm_FoundationsML_MultiClass_decision_tree_entropy_tangent_taylor_claim
-- name    : FoundationsML.MultiClass.decision_tree_entropy_tangent_taylor_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:37:11.958018+00:00
-- url     : https://prove2.me/theorems/800a8f4e-372c-5b7d-9292-d35f94a22981
-- title:
--   Taylor bound (74) for the entropy tangent value (Kearns–Mansour Lemma 12 proof; false as printed)
-- statement:
--   This is the Taylor upper bound (74) asserted in the proof of Lemma 12 in the Appendix of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 16. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper. As printed, the claim is **false**; this entry records it so that it can be refuted.
--
--   **Setting.** Let $H(x)=-x\log x-(1-x)\log(1-x)$ be the natural-logarithm binary entropy, with $H'(x)=\log(1-x)-\log x$. Let
--   $$F(q,\Delta)=H(q-\Delta)+\Delta H'(q-\Delta)$$
--   (Eq. (64)). Fix $\tau=0.4$, take $\gamma\in(0,9/35)$ and $q\in(0,1)$, and set
--   $$\delta=\frac{\gamma q(1-q)}{\tau(1-\tau)}.$$
--
--   **Claimed statement (Eq. (74)).**
--   $$F(q,\tau\delta)<H(q)+\frac{\gamma^2q(1-q)}{2(1-\tau)^2}+\frac13\,q\Big(\frac{\gamma(1-q)}{1-\tau}\Big)^3.$$
--
--   **Why it fails.** By Eq. (68), $F(q,\tau\delta)-H(q)=-q\log(1-x)-(1-q)\log(1+y)$, where $x=\gamma(1-q)/(1-\tau)$ and $y=\gamma q/(1-\tau)$. The bound (74) truncates $-\log(1-x)=x+x^2/2+x^3/3+x^4/4+\cdots$ after the cubic term. All the omitted terms are positive, so the truncation is not an upper bound. For instance, at $\gamma=q=1/4$ the left side exceeds the right side by about $5\cdot10^{-4}$. The conclusion (58) of Lemma 12 nevertheless appears to hold numerically for $\gamma<9/35$; only this step of its proof is invalid.
--
--   **Formalization Note.** $F(q,\tau\delta)$ is written out from its definition with $\tau=2/5$, and $\delta$ is given by a defining hypothesis.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 16, Appendix, proof of Lemma 12, Eq. (74) (with F from Eq. (64), tau = 0.4, gamma < 9/35). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_tangent_taylor_claim (γ q δ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 9 / 35)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ : δ = γ * q * (1 - q) / (2 / 5 * (1 - 2 / 5))) :
    -(q - 2 / 5 * δ) * Real.log (q - 2 / 5 * δ) -
        (1 - (q - 2 / 5 * δ)) * Real.log (1 - (q - 2 / 5 * δ)) +
        2 / 5 * δ * (Real.log (1 - (q - 2 / 5 * δ)) - Real.log (q - 2 / 5 * δ)) <
      (-q * Real.log q - (1 - q) * Real.log (1 - q)) +
        γ ^ 2 * q * (1 - q) / (2 * (1 - 2 / 5) ^ 2) +
        1 / 3 * q * (γ * (1 - q) / (1 - 2 / 5)) ^ 3 := by sorry

end FoundationsML.MultiClass
