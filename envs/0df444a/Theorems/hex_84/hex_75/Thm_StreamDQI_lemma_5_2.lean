-- Prove2me | Theorems.hex_84.hex_75.Thm_StreamDQI_lemma_5_2
-- name    : StreamDQI.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:08.767541+00:00
-- url     : https://prove2.me/theorems/84758009-b49a-59fa-ac2b-28a8d4dc4c1d
-- title:
--   Lemma 5.2 (p. 21): near-half-radius syndrome lists have size exp(O_τ(ℓ log(ℓ+1) + n/log³ n))
-- statement:
--   Fix $\tau\in(0,1/2)$ and $d=\lfloor\tau n\rfloor$. There are $C,q_0$ depending only on $\tau$ such that for every $\ell\ge1$ and prime $q\ge q_0$, $\max_{s\in\mathbb F_q^K}|E_{d+2}(s)|\le\exp\big(C(\ell\log_2(\ell+1)+n/(\log_2n)^3)\big)$, where $E_t(s)=\{e:\mathrm{wt}(e)\le t,\ G_He=s\}$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2610.01902v2, Lemma 5.2, p. 21

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma 5.2** (arXiv:2610.01902v2, p. 21). Fix `τ ∈ (0, 1/2)` and `d = ⌊τ n⌋`. For every
`ℓ ≥ 1` and prime `q ≥ Ω_τ(1)`,
`max_{s ∈ 𝔽_q^K} |E_{d+2}(s)| ≤ exp(O_τ(ℓ log(ℓ + 1) + n/(log n)³))`, where
`E_t(s) = {e ∈ Σ^n : wt(e) ≤ t, G_H e = s}`. -/
theorem lemma_5_2 (τ : ℝ) (hτ : 0 < τ) (hτ' : τ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ → q₀ ≤ q →
      ∀ s : Fin (Kdim q ℓ) → ZMod q,
        ((synList (ℓ := ℓ) ((dTau τ q : ℤ) + 2) s).card : ℝ) ≤
          Real.exp (C * ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1) +
            ((q : ℝ) - 1) / Real.logb 2 ((q : ℝ) - 1) ^ 3)) := by sorry

end StreamDQI
