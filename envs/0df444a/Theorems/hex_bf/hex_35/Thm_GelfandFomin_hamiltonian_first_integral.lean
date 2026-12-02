-- Prove2me | Theorems.hex_bf.hex_35.Thm_GelfandFomin_hamiltonian_first_integral
-- name    : GelfandFomin.hamiltonian_first_integral
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:07:48.388574+00:00
-- url     : https://prove2.me/theorems/bf35733c-4b23-5c38-9598-ac9861cbe340
-- title:
--   Sec. 17: H = -F + p(y') is a first integral
-- statement:
--   Let $y$ be a curve in a real normed space $E$ and $F=F(y,y')$ with partial derivatives $F_y,F_p$ (continuous linear maps $E\to\mathbb R$). If $y$ satisfies the Euler equations $\frac{d}{dx}F_p(y,y')=F_y(y,y')$ on $[a,b]$, then $F_p(y,y')(y')-F(y,y')$ is constant on $[a,b]$.
-- source:
--   I. M. Gelfand and S. V. Fomin, Calculus of Variations (Prentice-Hall 1963; Dover 2000), Ch. 4, Sec. 17, p. 70

import Mathlib

namespace GelfandFomin
open Set
theorem hamiltonian_first_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → ℝ} {Fy Fp : E → E → E →L[ℝ] ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : E × E => F q.1 q.2)
      ((Fy u p).comp (ContinuousLinearMap.fst ℝ E E) + (Fp u p).comp (ContinuousLinearMap.snd ℝ E E))
      (u, p))
    {y y' y'' : ℝ → E} {a b : ℝ}
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (y' x) x) (hy' : ∀ x ∈ Icc a b, HasDerivAt y' (y'' x) x)
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp (y t) (y' t)) (Fy (y x) (y' x)) x) :
    ∀ x ∈ Icc a b, Fp (y x) (y' x) (y' x) - F (y x) (y' x) =
      Fp (y a) (y' a) (y' a) - F (y a) (y' a) := by sorry
end GelfandFomin
