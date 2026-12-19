-- Prove2me | Theorems.hex_db.hex_5a.Thm_DeliberationMatching_lemma_5_3
-- name    : DeliberationMatching.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:05.592203+00:00
-- url     : https://prove2.me/theorems/db5a5706-c292-5154-a1a4-588d7f77a418
-- title:
--   Lemma 5.3 — a counter-monotone coupling minimizes $\Phi_R$ (corrected: strict premise $x_1<x_2$)
-- statement:
--   Let $D_X,D_Y$ be finitely supported probability distributions on $\mathbb R$ and $R>0$. There is a coupling $\pi^*$ of $D_X$ and $D_Y$ that is counter-monotone ($x_1<x_2\Rightarrow y_1\ge y_2$ for support points) and minimizes the objective $\Phi_R$ among all couplings: $\Phi_R(\pi^*)\le\Phi_R(\pi)$ for every coupling $\pi$. In $\Phi_R$, $Z_{\min}$ uses $\|X\|_\infty$, $\|Y\|_\infty$ of $D_X,D_Y$ and $\|X+Y\|_\infty$ of the coupling.
--
--   Differences from the source:
--   - correction: coupled counter-monotonically: if X(v₁) ⩽ X(v₂) then Y(v₁) ⩾ Y(v₂) → x₁ < x₂ → y₁ ≥ y₂ on the support of the coupling; reason: the printed non-strict premise forces equal Y on equal X and is unsatisfiable when an atom of D_X must be split: D_X = δ₀, D_Y = (δ₀ + δ₁)/2 has the single coupling with support {(0,0),(0,1)}, and the printed condition demands 0 ≥ 1; the proof (p. 15, PDF 17) swaps exactly the pairs with x₁ < x₂ and y₁ < y₂, and Remark 5.6 orders ties arbitrarily
--   - reading: distributions D_X, D_Y on V; minimized over X ∼ D_X and Y ∼ D_Y → finitely supported laws on ℝ; minimum over all finitely supported couplings, with ∥X + Y∥∞ the max of |x + y| over the coupling's support; reason: Section 5.3 defines a coupling as a joint assignment preserving D_X, D_Y under ρ on a finite support; its law is such a coupling
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.3, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_19.hex_f6.Def_DeliberationMatching_Coupling

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.3 (Counter-monotone coupling of `X`, `Y`)** (arXiv:2511.00986v2, p. 14): fix the
finitely supported laws `D_X = P`, `D_Y = Q` and `R > 0`. Among all couplings of `P` and `Q`, the
objective `Φ_R` is minimized by a counter-monotone coupling (`x₁ < x₂ → y₁ ≥ y₂` on its
support), where `Z_min` uses the norms of `P`, `Q` and of `X + Y` under the coupling. -/
theorem lemma_5_3 (P Q : ℝ →₀ ℝ) (hP : IsFinDist P) (hQ : IsFinDist Q) (R : ℝ) (hR : 0 < R) :
    ∃ π : (ℝ × ℝ) →₀ ℝ, IsCoupling P Q π ∧ IsCounterMonotone π ∧
      ∀ π' : (ℝ × ℝ) →₀ ℝ, IsCoupling P Q π' → couplingPhi R P Q π ≤ couplingPhi R P Q π' := by sorry

end DeliberationMatching
