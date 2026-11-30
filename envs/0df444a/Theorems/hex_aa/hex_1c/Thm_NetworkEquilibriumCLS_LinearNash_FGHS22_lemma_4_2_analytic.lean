-- Prove2me | Theorems.hex_aa.hex_1c.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_2_analytic
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_2_analytic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:29:31.00017+00:00
-- url     : https://prove2.me/theorems/aa1cfda7-bb09-542a-8e50-5cab67543a51
-- title:
--   Bicubic grid interpolation is $C^1$ with Lipschitz gradient (FGHS22 Lemma 4.2)
-- statement:
--   Let $D$ assign to every integer grid point a value $f$ and slopes $f_x,f_y$, with $|f|\le B$ and $|f_x|,|f_y|\le1$. Let $F$ be the bicubic grid interpolation of $D$ on $\{0,\dots,N\}^2$ ($N\ge1$), with partial derivatives $F_x,F_y$. Put $L=2^{10}(B+1)$. Then for all points $z=(x,y)$ and $z'=(x',y')$ of $[0,N]^2$:
--
--   1. $|F(z')-F(z)|\le L\,\|z'-z\|_2$;
--   2. $\|\nabla F(z')-\nabla F(z)\|_2\le L\,\|z'-z\|_2$, where $\nabla F=(F_x,F_y)$;
--   3. $\big|F(z')-F(z)-\nabla F(z)\cdot(z'-z)\big|\le \tfrac L2\,\|z'-z\|_2^2$.
--
--   These are the first two bullets of Lemma 4.2. The interpolation is continuously differentiable on $\mathbb R^2$, because neighbouring squares agree in value and gradient along shared edges. Moreover $F$ and $\nabla F$ are Lipschitz on $[0,N]^2$; the Taylor bound in item 3 is the form of this needed for the promise of 2D-KKT.
--
--   **Formalization Note** The source uses $L=2^{18}N$ for its specific values, which are bounded by $2^3N$. Here the constant is stated for an arbitrary value bound $B$.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Lemma 4.2 and its proof (p.40–41)

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_2_analytic (D : ℤ → ℤ → Corner) (N : ℕ) (hN : 1 ≤ N) (B : ℝ)
    (hD : ∀ i j, |(D i j).v| ≤ B ∧ |(D i j).gx| ≤ 1 ∧ |(D i j).gy| ≤ 1) :
    ∀ x y x' y' : ℝ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ x' → x' ≤ N → 0 ≤ y' → y' ≤ N →
      |gridF D N x' y' - gridF D N x y| ≤
          2 ^ 10 * (B + 1) * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      Real.sqrt ((gridFx D N x' y' - gridFx D N x y) ^ 2 + (gridFy D N x' y' - gridFy D N x y) ^ 2) ≤
          2 ^ 10 * (B + 1) * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      |gridF D N x' y' - gridF D N x y - (gridFx D N x y * (x' - x) + gridFy D N x y * (y' - y))| ≤
          2 ^ 10 * (B + 1) / 2 * ((x' - x) ^ 2 + (y' - y) ^ 2) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
