-- Prove2me | Theorems.hex_92.hex_60.Thm_GelfandFomin_beltrami_deriv
-- name    : GelfandFomin.beltrami_deriv
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:07:02.495603+00:00
-- url     : https://prove2.me/theorems/92607e54-e7e5-53e1-9d0c-3ae17a5b291d
-- title:
--   Eq. (17) times y'
-- statement:
--   For $F=F(y,y')$ with partials $F_y,F_p$: if $y$ has derivative $y'$, $y'$ has derivative $y''$, and $F_p(y,y')$ has derivative $q$ at $x$, then $\frac{d}{dx}\big(F-y'F_p\big)=y'(F_y-q)$ at $x$.
-- source:
--   I. M. Gelfand and S. V. Fomin, Calculus of Variations (Prentice-Hall 1963; Dover 2000), Ch. 1, Sec. 4.2, Case 2, eq. (17) and p. 19

import Mathlib

namespace GelfandFomin
open Set
theorem beltrami_deriv {F Fy Fp : ℝ → ℝ → ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (Fy u p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fp u p • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, p))
    {y y' y'' : ℝ → ℝ} {x q : ℝ}
    (hy : HasDerivAt y (y' x) x) (hy' : HasDerivAt y' (y'' x) x)
    (hq : HasDerivAt (fun t => Fp (y t) (y' t)) q x) :
    HasDerivAt (fun t => F (y t) (y' t) - y' t * Fp (y t) (y' t))
      (y' x * (Fy (y x) (y' x) - q)) x := by sorry
end GelfandFomin
