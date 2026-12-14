-- Prove2me | Theorems.hex_56.hex_42.Thm_ThermalShadow_lemma_5
-- name    : ThermalShadow.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:29.022285+00:00
-- url     : https://prove2.me/theorems/56429f65-cf65-54e1-b336-21cd0b041d3d
-- title:
--   Lemma 5 — $\beta\ge n\ln2+r$ gives $\|\rho_\beta-\rho_\infty\|_{TV}\le e^{-r}$ for a Boolean energy with a zero
-- statement:
--   For every $n$, every real $r$, every $\beta\ge n\ln2+r$ and every $f:\{0,1\}^n\to\{0,1\}$ with at least one zero,
--   $$\|\rho_\beta-\rho_\infty\|_{TV}=\tfrac12\sum_b|\rho_\beta(b)-\rho_\infty(b)|\le e^{-r},$$
--   where $\rho_\beta(b)\propto e^{-\beta f(b)}$ and $\rho_\infty$ is uniform on $f^{-1}(0)$.
--
--   Differences from the source:
--   - encoding: f : {0,1}^n → {0,1} → f : (Fin n → Bool) → Bool with true read as 1; reason: Lean convention; same functions
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 5, p. 18

import Mathlib
import Definitions.hex_21.hex_e2.Def_ThermalShadow_BoolGibbs

/-!
# Lemma 5 — low-temperature Gibbs distributions of a Boolean energy are close to zero temperature

Chen, Gilyén, arXiv:2603.16845v2, Lemma 5, p. 18.

For every `n`, every real `r`, every `β ≥ n ln 2 + r` and every `f : {0,1}^n → {0,1}` with at least
one zero, `‖ρ_β − ρ_∞‖_TV ≤ e^{−r}`. Here `ρ_β(b) ∝ e^{−βf(b)}`, `ρ_∞` is uniform on
`f^{−1}(0)`, and `‖·‖_TV` is half the `ℓ₁` distance.
-/

namespace ThermalShadow

/-- **Lemma 5** (arXiv:2603.16845v2, p. 18). -/
theorem lemma_5 (n : ℕ) (r β : ℝ) (f : (Fin n → Bool) → Bool)
    (hβ : Real.log 2 * n + r ≤ β) (hf : ∃ b, f b = false) :
    tvDist (boolGibbs β f) (boolGibbsInf f) ≤ Real.exp (-r) := by sorry

end ThermalShadow
