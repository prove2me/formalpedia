-- Prove2me | Theorems.hex_73.hex_18.Thm_NearestDSM_lemma_3_16_equivClass_proximity
-- name    : NearestDSM.lemma_3_16_equivClass_proximity
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-15T22:04:48.27667+00:00
-- url     : https://prove2.me/theorems/73180097-d199-5863-81ff-4f9d95c1c07d
-- title:
--   Equivalence-class local stability near $[y^*]$
-- statement:
--   Suppose (y^*) = 0$ for ^* \in \mathbb{R}^{2(n+1)-1}$. There exist $\varepsilon_1 > 0$ and $\kappa_1 > 0$ such that for every $ with $\mathrm{dist}(y, [y^*]) < \varepsilon_1$ and every $\tilde{y} \in [y]$,
--
--   \mathrm{dist}(\tilde{y}, [y^*]) \le \kappa_1 \, \mathrm{dist}(y, [y^*]).
--
--   This captures the polyhedral Hoffman error-bound and sign-persistence half of Lemma 3.16.
-- source:
--   Hu, Im, Li & Wolkowicz, A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix Problem, arXiv:2107.09631v1, Lemma 3.16 (Part 1), p.21

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass

namespace NearestDSM

theorem lemma_3_16_equivClass_proximity {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ys : Dual n) (hs : Fres Xh ys = 0) :
    ∃ ε₁ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∀ y : Dual n,
      Metric.infDist y (equivClass Xh ys) < ε₁ →
        ∀ yt ∈ equivClass Xh y, Metric.infDist yt (equivClass Xh ys) ≤ κ₁ * Metric.infDist y (equivClass Xh ys) := by sorry

end NearestDSM
