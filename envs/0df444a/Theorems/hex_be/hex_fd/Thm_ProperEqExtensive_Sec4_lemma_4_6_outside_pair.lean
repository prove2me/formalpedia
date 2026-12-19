-- Prove2me | Theorems.hex_be.hex_fd.Thm_ProperEqExtensive_Sec4_lemma_4_6_outside_pair
-- name    : ProperEqExtensive.Sec4.lemma_4_6_outside_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:33:13.189489+00:00
-- url     : https://prove2.me/theorems/befd0407-6b39-5530-8dfa-85a3456e960a
-- title:
--   Lemma 4.6: rank exponents order the outside-$S^*$ values within a slot
-- statement:
--   Let $D>0$, $0<\varepsilon\le1$, $0\le X\le Y$, and let $k,k'\in\mathbb N$ with $k\ge k'+1$. Then
--
--   $$\frac XD\,\varepsilon^{k}\ \le\ \varepsilon\cdot\frac YD\,\varepsilon^{k'} .$$
--
--   This is the case of the final paragraph of the proof of Lemma 4.6 in which both vertices $s\prec s'$ lie outside $S^*$. There $\lambda^*(\cdot)=\frac{x^*[\sigma^*]}{4N^2d}\varepsilon^{N(\cdot)}$ with $D=4N^2d$, $X$ and $Y$ are the anchor masses of $s$ and $s'$, and $N(s)\ge N(s')+1$ because every vertex better than $s'$ is better than $s$, and so is $s'$ itself. Within a common slot ($X\le Y$), the exponent of $\varepsilon$ alone already enforces the $\varepsilon$-proper condition $\lambda^*(s)\le\varepsilon\,\lambda^*(s')$; across slots the gap of Lemma 4.6 is used instead.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.6, final paragraph (λ*(s) = x*[σ*]/(4N²d)·ε^{N(s)}, N(s) = |{s' : s ≺ s'}|), p. 13 (PDF p. 15).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_outside_pair (D ε X Y : ℝ) (hD : 0 < D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hX : 0 ≤ X) (hXY : X ≤ Y) (k k' : ℕ) (hk : k' + 1 ≤ k) :
    X / D * ε ^ k ≤ ε * (Y / D * ε ^ k') := by sorry

end ProperEqExtensive.Sec4
