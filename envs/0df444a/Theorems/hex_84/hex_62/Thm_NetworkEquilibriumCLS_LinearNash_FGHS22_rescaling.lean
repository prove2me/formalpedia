-- Prove2me | Theorems.hex_84.hex_62.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_rescaling
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.rescaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:14:20.164492+00:00
-- url     : https://prove2.me/theorems/84625861-d243-58e5-bc0b-7baa7ef0712a
-- title:
--   Re-scaling from $[0,N]^2$ to $[0,1]^2$ (FGHS22 §4.4)
-- statement:
--   Let $F:\mathbb R^2\to\mathbb R$ with a candidate gradient $(F_x,F_y)$, and let $N\ge1$ and $L\ge0$. Suppose that on $[0,N]^2$:
--
--   1. $F$ is $L$-Lipschitz in the Euclidean norm;
--   2. $(F_x,F_y)$ is $L$-Lipschitz in the Euclidean norm;
--   3. the first-order Taylor bound $|F(z')-F(z)-\nabla F(z)\cdot(z'-z)|\le \tfrac L2\|z'-z\|_2^2$ holds.
--
--   Define on $[0,1]^2$
--
--   $$\widehat f(x)=\tfrac1N F(Nx),\qquad \widehat\nabla(x)=\big(F_x(Nx),F_y(Nx)\big).$$
--
--   Then $\widehat f$ and $\widehat\nabla$ satisfy the same three properties on $[0,1]^2$ with the constant $\widehat L=N\cdot L$:
--
--   $$|\widehat f(x)-\widehat f(y)|\le\widehat L\|x-y\|_2,\qquad \|\widehat\nabla(x)-\widehat\nabla(y)\|_2\le\widehat L\|x-y\|_2,$$
--
--   $$\big|\widehat f(y)-\widehat f(x)-\widehat\nabla(x)\cdot(y-x)\big|\le\tfrac{\widehat L}{2}\|y-x\|_2^2.$$
--
--   This is the re-scaling step at the end of the proof of Theorem 4.1. It shows that the constructed 2D-KKT instance on the unit square satisfies the promise that no violation solutions exist.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.4 'Re-scaling' (p.49)

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem rescaling (F Fx Fy : ℝ → ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ x y x' y' : ℝ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ x' → x' ≤ N → 0 ≤ y' → y' ≤ N →
      |F x' y' - F x y| ≤ L * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      Real.sqrt ((Fx x' y' - Fx x y) ^ 2 + (Fy x' y' - Fy x y) ^ 2) ≤
          L * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      |F x' y' - F x y - (Fx x y * (x' - x) + Fy x y * (y' - y))| ≤
          L / 2 * ((x' - x) ^ 2 + (y' - y) ^ 2)) :
    ∀ x y : Fin 2 → ℝ, InCube x → InCube y →
      |F (N * x 0) (N * x 1) / N - F (N * y 0) (N * y 1) / N| ≤ (N * L) * norm2 (x - y) ∧
      norm2 ((fun i : Fin 2 => if i = 0 then Fx (N * x 0) (N * x 1) else Fy (N * x 0) (N * x 1)) -
          (fun i : Fin 2 => if i = 0 then Fx (N * y 0) (N * y 1) else Fy (N * y 0) (N * y 1))) ≤
        (N * L) * norm2 (x - y) ∧
      |F (N * y 0) (N * y 1) / N - F (N * x 0) (N * x 1) / N -
          ∑ i : Fin 2, (if i = 0 then Fx (N * x 0) (N * x 1) else Fy (N * x 0) (N * x 1)) * (y i - x i)| ≤
        (N * L) / 2 * norm2 (y - x) ^ 2 := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
