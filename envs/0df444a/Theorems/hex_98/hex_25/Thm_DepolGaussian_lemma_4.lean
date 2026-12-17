-- Prove2me | Theorems.hex_98.hex_25.Thm_DepolGaussian_lemma_4
-- name    : DepolGaussian.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:14.742658+00:00
-- url     : https://prove2.me/theorems/9825ea59-5b1e-5d41-a846-32d8dd48cd28
-- title:
--   Lemma 4 (with the explicit threshold of Lemma III.2): $P_{\pi_s}(|s/N-\frac{2\eta}{1+\eta}|>\delta_2)\le\frac{1+\eta}\eta\,c\,e^{-2N^2\delta_2^2/(N+1)}$ for $N>\frac1{\delta_2}\frac{1-\eta}{1+\eta}$
-- statement:
--   For $0<\eta\le1$, $0<\delta_2\le1$, $c=e^{4(1-\eta)/(1+\eta)}$ and every $N>\frac1{\delta_2}\frac{1-\eta}{1+\eta}$,
--   $$P_{\pi_s}\Big(\Big|\frac sN-\frac{2\eta}{1+\eta}\Big|>\delta_2\Big)=\sum_{\substack{0\le s\le N\\|s/N-2\eta/(1+\eta)|>\delta_2}}\pi_s\le\frac{1+\eta}\eta\,c\,\exp\Big(-\frac{2N^2\delta_2^2}{N+1}\Big).$$
--
--   Differences from the source:
--   - generalization: 'for sufficiently large N' (main text, p. 3) → for every N > (1/δ₂)(1−η)/(1+η); reason: the explicit threshold is the paper's own Lemma III.2 (p. 16); it implies the main-text form
--   - reading: η not restated → 0 < η ≤ 1; reason: π_s and (1+η)/η need η > 0
-- source:
--   arXiv:2609.39747v3, Lemma 4, p. 3

import Mathlib
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussian

/-- Lemma 4 (arXiv:2609.39747v3, p. 3), at the explicit threshold of Lemma III.2 (p. 16).
For `η ∈ (0,1]`, `0 < δ₂ ≤ 1`, `c = e^{4(1−η)/(1+η)}` and every `N > (1/δ₂)(1−η)/(1+η)`, the
retained-qubit distribution `π_s` (Eq. (11)) satisfies
`P_{π_s}(|s/N − 2η/(1+η)| > δ₂) ≤ ((1+η)/η) c exp(−2N²δ₂²/(N+1))`. -/
theorem lemma_4 (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (δ₂ : ℝ) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1)
    (N : ℕ) (hN : 1 / δ₂ * ((1 - η) / (1 + η)) < (N : ℝ)) :
    ∑ s ∈ (Finset.range (N + 1)).filter
        (fun s : ℕ => δ₂ < |(s : ℝ) / N - 2 * η / (1 + η)|), piS η N s ≤
      (1 + η) / η * Real.exp (4 * (1 - η) / (1 + η)) *
        Real.exp (-(2 * (N : ℝ) ^ 2 * δ₂ ^ 2) / ((N : ℝ) + 1)) := by sorry

end DepolGaussian
