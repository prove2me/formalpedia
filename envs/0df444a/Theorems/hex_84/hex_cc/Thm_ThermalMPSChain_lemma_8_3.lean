-- Prove2me | Theorems.hex_84.hex_cc.Thm_ThermalMPSChain_lemma_8_3
-- name    : ThermalMPSChain.lemma_8_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:44.940181+00:00
-- url     : https://prove2.me/theorems/84cc938c-018a-501d-875b-172a068c1d00
-- title:
--   Lemma 8.3 — the maximiser t* of (Δ/log t)^t over t ≥ 2 has t* ≤ e^Δ and value ≤ exp(exp Δ)
-- statement:
--   Let $\Delta\ge3$ and $f(t)=(\Delta/\log t)^t$ (natural logarithm), $t\ge2$. Then (i) over the integers $t\ge2$, $f$ attains its maximum and every maximiser $t_*=\arg\max_{t\ge2}f(t)$ satisfies $t_*\le\exp(\Delta)$ and $f(t_*)\le\exp(\exp(\Delta))$; (ii) the same holds over the reals $t\in[2,\infty)$.
--
--   Differences from the source:
--   - generalization: t* = argmax_{t ≥ 2} (Δ/log t)^t (domain of t unspecified) → both readings are stated: over the integers t ≥ 2 and over the reals t ≥ 2; in each, a maximiser exists and every maximiser satisfies both bounds; reason: the lemma is applied to integer t in Lemma 8.4 while its proof maximises over real x ∈ [2, ∞); stating both specializes to either reading; 'argmax' is read as any maximiser
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 8.3, p. 21 (PDF p. 23)

import Mathlib

set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 8.3 (Supremum of a function).** arXiv:2602.13386v2, Lemma 8.3, p. 21.

Let `Δ ≥ 3` and `f(t) = (Δ / log t)^t` (natural logarithm), `t ≥ 2`. Then (i) over the integers
`t ≥ 2`, `f` attains its maximum and every maximiser `t_*` satisfies `t_* ≤ exp(Δ)` and
`f(t_*) ≤ exp(exp(Δ))`; and (ii) the same holds over the reals `t ∈ [2, ∞)`.

**Formalization Note.** The lemma does not say whether `t` is an integer (it is applied to integer
`t` in Lemma 8.4, while its proof maximises over real `x ∈ [2, ∞)`); both readings are stated. -/
theorem lemma_8_3 (Δ : ℝ) (hΔ : 3 ≤ Δ) :
    ((∃ t₀ : ℕ, 2 ≤ t₀ ∧
        ∀ t : ℕ, 2 ≤ t → (Δ / Real.log t) ^ t ≤ (Δ / Real.log t₀) ^ t₀) ∧
    ∀ t₀ : ℕ, 2 ≤ t₀ → (∀ t : ℕ, 2 ≤ t → (Δ / Real.log t) ^ t ≤ (Δ / Real.log t₀) ^ t₀) →
      (t₀ : ℝ) ≤ Real.exp Δ ∧ (Δ / Real.log t₀) ^ t₀ ≤ Real.exp (Real.exp Δ)) ∧
    (∃ x₀ : ℝ, 2 ≤ x₀ ∧
        ∀ x : ℝ, 2 ≤ x → (Δ / Real.log x) ^ x ≤ (Δ / Real.log x₀) ^ x₀) ∧
    ∀ x₀ : ℝ, 2 ≤ x₀ → (∀ x : ℝ, 2 ≤ x → (Δ / Real.log x) ^ x ≤ (Δ / Real.log x₀) ^ x₀) →
      x₀ ≤ Real.exp Δ ∧ (Δ / Real.log x₀) ^ x₀ ≤ Real.exp (Real.exp Δ) := by sorry

end ThermalMPSChain
