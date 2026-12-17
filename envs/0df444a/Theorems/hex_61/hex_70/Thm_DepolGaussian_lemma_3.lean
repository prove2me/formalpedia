-- Prove2me | Theorems.hex_61.hex_70.Thm_DepolGaussian_lemma_3
-- name    : DepolGaussian.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:40.400849+00:00
-- url     : https://prove2.me/theorems/61704c56-2af3-5ba9-806e-d59047fd8812
-- title:
--   Lemma 3: $P_{p_N}(|N/M-\eta|>\delta_1)\le\frac{1+\eta}\eta e^{-M\delta_1^2/2}$
-- statement:
--   For $0<\eta\le1$, every $\delta_1>0$ and every $M\ge1$,
--   $$P_{p_N}\Big(\Big|\frac NM-\eta\Big|>\delta_1\Big)=\sum_{\substack{N\le M,\ N\equiv M\ (2)\\ |N/M-\eta|>\delta_1}}p_N\le\frac{1+\eta}\eta\exp\Big(-\frac{M\delta_1^2}2\Big),$$
--   with $p_N$ the sector probabilities of Eq. (9).
--
--   Differences from the source:
--   - encoding: p_N of Eq. (9) → pN = m_{M,N}(ab)^{(M−N)/2} q_N; reason: equal to (9) for η > 0 (Lemma II.2, Theorem 1)
--   - reading: 'every M' → M ≥ 1; reason: N/M is undefined at M = 0
--   - reading: η not restated → 0 < η ≤ 1; reason: the bound (1+η)/η needs η > 0
-- source:
--   arXiv:2609.39747v3, Lemma 3, p. 3

import Mathlib
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussian

/-- Lemma 3 (arXiv:2609.39747v3, p. 3; proved as Lemma III.1, p. 15). For `η ∈ (0,1]`, every
`δ₁ > 0` and every `M ≥ 1`, the sector distribution `p_N` (Eq. (9)) satisfies
`P_{p_N}(|N/M − η| > δ₁) = ∑_{N sector, |N/M − η| > δ₁} p_N ≤ ((1+η)/η) exp(−M δ₁²/2)`. -/
theorem lemma_3 (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (δ₁ : ℝ) (hδ : 0 < δ₁) (M : ℕ)
    (hM : 1 ≤ M) :
    ∑ N ∈ (Finset.range (M + 1)).filter
        (fun N : ℕ => N % 2 = M % 2 ∧ δ₁ < |(N : ℝ) / M - η|), pN η M N ≤
      (1 + η) / η * Real.exp (-(M * δ₁ ^ 2) / 2) := by sorry

end DepolGaussian
