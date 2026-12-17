-- Prove2me | Theorems.hex_8d.hex_d9.Thm_DownstreamSwap_lemma_1
-- name    : DownstreamSwap.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:33.92139+00:00
-- url     : https://prove2.me/theorems/8dd9ea15-a3a8-539e-a77e-72b1a28df6ab
-- title:
--   Lemma 1 — downstream swap regret is at most $2L$ times the bias summed over best-response regions
-- statement:
--   Let $C\subseteq\mathbb R^d$ be convex and compact, $A$ a finite nonempty action set with a fixed linear order, $u:A\times C\to[0,1]$ affine in its second argument, and $L$ such that $|u(a,x)-u(a,y)|\le L\|x-y\|_\infty$ for all $a\in A$ and $x,y\in C$. Then for every transcript $\pi_T$ in $C$,
--   $$\mathrm{DSR}_{\pi_T}(u)\le 2L\sum_{a\in A}\beta(S_{u,a}).$$
--
--   Differences from the source:
--   - encoding: action set A with a fixed ordering; L an upper bound for the ℓ∞-Lipschitz constant in the second argument → A any finite nonempty type with a linear order (smallest-index tie-break); |u a x − u a y| ≤ L‖x − y‖_∞ for all a and x, y ∈ C; the transcript lies in C; reason: the model of Section 1.1 (forecasts and outcomes lie in C)
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 1, p. 5

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model

namespace DownstreamSwap

/-- **Lemma 1** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 1, p. 5; quoted from Noarov et al. 2025). Fix any agent with utility
function `u : A × C → [0,1]`. Let `L` be an upper bound for the `ℓ∞`-Lipschitz constant for the
second argument. Then `DSR_{π_T}(u) ≤ 2L ∑_{a ∈ A} β(S_{u,a})`.

**Formalization Note.**
* `C ⊆ ℝ^d` is convex and compact (Section 1.1); the transcript lies in `C`.
* The action set `A` is any finite nonempty type with a linear order (the fixed tie-breaking
  order); `u` is affine in the outcome with values in `[0,1]` on `C`.
* "`L` an upper bound for the `ℓ∞`-Lipschitz constant for the second argument" is
  `|u a x − u a y| ≤ L ‖x − y‖_∞` for every action `a` and `x, y ∈ C`.
-/
theorem lemma_1 {d T : ℕ} {A : Type*} [Fintype A] [LinearOrder A] [Nonempty A]
    (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C) (hcomp : IsCompact C)
    (u : A → (Fin d → ℝ) → ℝ) (hu : IsUtility C u) (L : ℝ)
    (hL : ∀ a, ∀ x ∈ C, ∀ y ∈ C, |u a x - u a y| ≤ L * ‖x - y‖)
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (hπ : ∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) :
    dsr π u ≤ 2 * L * ∑ a, bias π (brRegion C u a) := by sorry

end DownstreamSwap
