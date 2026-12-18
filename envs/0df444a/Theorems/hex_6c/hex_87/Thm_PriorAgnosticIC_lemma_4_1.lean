-- Prove2me | Theorems.hex_6c.hex_87.Thm_PriorAgnosticIC_lemma_4_1
-- name    : PriorAgnosticIC.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:35.687432+00:00
-- url     : https://prove2.me/theorems/6c8766c5-f31d-58f0-98ab-5dc7ff0d80f6
-- title:
--   Lemma 4.1 — per-round gap under slowly moving means: $\mu_{t,a}-\mu_{t,b}\ge\mathrm{gap}_{\mu,\mathcal D}(a)-2\rho\Psi_{\mathcal D}(t)$
-- statement:
--   Let $\mu=(\mu_1,\dots,\mu_T)$, $\mu_t\in[0,1]^A$, satisfy $\|\mu_{t+1}-\mu_t\|_\infty\le\rho$ for each $t\in[T-1]$. Then for any two distinct actions $a\ne b$, any round $t$ and any temporal belief $\mathcal D\in\Delta([T])$, $\mu_{t,a}-\mu_{t,b}\ge\mathrm{gap}_{\mu,\mathcal D}(a)-2\rho\Psi_{\mathcal D}(t)$.
--
--   Differences from the source:
--   - reading: for any two actions a, b ∈ A → for any two distinct actions a ≠ b; reason: for a = b the inequality is 0 ≥ gap(a) and fails (ρ = 0, µ_t ≡ (1,0)); the proof's last step uses gap(a) ≤ E_D[µ_a − µ_b], which needs b ≠ a, and Lemma 4.5 applies it to b ≠ a
--   - encoding: µ_{t,a} − µ_{t,b} ≥ gap_{µ,D}(a) − 2ρΨ_D(t) with gap a minimum over b ≠ a → gap D µ a ≤ µ_{t,a} − µ_{t,b} + 2ρΨ_D(t) in WithTop ℝ, gap a Finset.inf over b ≠ a; reason: same inequality; the empty minimum is +∞ as in the paper
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 4.1, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41

set_option autoImplicit false

namespace PriorAgnosticIC

/-- **Lemma 4.1.** For a mean sequence `µ ∈ ([0,1]^A)^T` with `‖µ_{t+1} − µ_t‖_∞ ≤ ρ`, any two
distinct actions `a ≠ b`, any round `t` and any temporal belief `D`:
`µ_{t,a} − µ_{t,b} ≥ gap_{µ,D}(a) − 2ρ Ψ_D(t)`, written `gap_{µ,D}(a) ≤ µ_{t,a} − µ_{t,b} + 2ρΨ_D(t)`
in `WithTop ℝ`.

arXiv:2602.20465v1, Lemma 4.1, p. 12 (PDF 12; restated with proof p. 24-25). -/
theorem lemma_4_1 {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (ρ : ℝ)
    (μ : Fin T → A → ℝ) (hμ : ∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) (hslow : IsRhoSlow μ ρ)
    (D : Fin T → ℝ) (hD : IsTemporalBelief D) (a b : A) (hab : a ≠ b) (t : Fin T) :
    gap D μ a ≤ ((μ t a - μ t b + 2 * ρ * psiD D t : ℝ) : WithTop ℝ) := by sorry

end PriorAgnosticIC
