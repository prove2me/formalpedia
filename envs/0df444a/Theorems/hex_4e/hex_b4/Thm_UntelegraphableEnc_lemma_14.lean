-- Prove2me | Theorems.hex_4e.hex_b4.Thm_UntelegraphableEnc_lemma_14
-- name    : UntelegraphableEnc.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:59.683304+00:00
-- url     : https://prove2.me/theorems/4eb44d0a-24b9-5c5f-98aa-7312cd65d402
-- title:
--   Lemma 14 — majority-vote amplification: 1/2 + (1/3)√t δ ≤ B_t(1/2 + δ) ≤ 1/2 + √t δ
-- statement:
--   **Lemma 14.** Let $p=\frac12+\delta$. Suppose that $t\ge4$ and $\delta\le\frac1{2\sqrt{t-1}}$. Then
--   $$\frac12+\frac13\sqrt t\,\delta\le c_{t\to1}(\mathcal Q_{r,2}|\mathcal A^{(t)})\le\frac12+\sqrt t\,\delta ,$$
--   where $c_{t\to1}(\mathcal Q_{r,2}|\mathcal A^{(t)})$ is the majority-vote probability $B_t(p)$ displayed above the lemma: $B_t(p)=\sum_{\ell=(t+1)/2}^t\binom t\ell p^\ell(1-p)^{t-\ell}$ for odd $t$ and $\sum_{\ell=t/2+1}^t\binom t\ell p^\ell(1-p)^{t-\ell}+\frac12\binom t{t/2}(p(1-p))^{t/2}$ for even $t$. Here $\delta\ge0$.
--
--   Differences from the source:
--   - reading: $c_{t\to1}(\mathcal Q_{r,2}|\mathcal A^{(t)})$ → the displayed majority-vote expression $B_t(p)$; reason: the paper identifies the two by the display above the lemma; the attack (each copy measured in an independent uniformly random basis) is not formalized, and the formal tuple $\mathcal A^{(t)}$ with a common basis does not have i.i.d. outcomes
--   - reading: $\delta$ with only $\delta\le\frac1{2\sqrt{t-1}}$ stated → $0\le\delta\le\frac1{2\sqrt{t-1}}$; reason: $p=\frac12+\delta$ is the winning probability of the attack $\mathcal A$ (Proposition 11), which exceeds $\frac12$; for $\delta<0$ the lower bound fails by the symmetry $B_t(\frac12-\delta)=1-B_t(\frac12+\delta)$
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Lemma 14, p. 27

import Mathlib
import Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Lemma 14** (arXiv:2510.00903v1, Lemma 14, p. 27). Let `p = 1/2 + δ`. Suppose that `t ≥ 4` and
`δ ≤ 1/(2√(t−1))`. Then `1/2 + (1/3)√t δ ≤ c_{t→1}(Q_{r,2}|A^{(t)}) ≤ 1/2 + √t δ`.

Stated for the majority-vote probability `B_t(p)` displayed above the lemma (`majorityWin t p`),
which the paper writes `c_{t→1}(Q_{r,2}|A^{(t)})`; `δ ≥ 0` (the one-round advantage). -/
theorem lemma_14 (t : ℕ) (ht : 4 ≤ t) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (2 * Real.sqrt ((t : ℝ) - 1))) :
    1 / 2 + (1 / 3) * Real.sqrt t * δ ≤ majorityWin t (1 / 2 + δ) ∧
      majorityWin t (1 / 2 + δ) ≤ 1 / 2 + Real.sqrt t * δ := by sorry

end UntelegraphableEnc
