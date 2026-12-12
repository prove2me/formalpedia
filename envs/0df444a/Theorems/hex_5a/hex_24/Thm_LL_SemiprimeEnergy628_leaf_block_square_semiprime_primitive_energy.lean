-- Prove2me | Theorems.hex_5a.hex_24.Thm_LL_SemiprimeEnergy628_leaf_block_square_semiprime_primitive_energy
-- name    : LL_SemiprimeEnergy628.leaf_block_square_semiprime_primitive_energy
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-12T21:05:09.073624+00:00
-- url     : https://prove2.me/theorems/5a2493ff-c26d-5a41-83db-ed08aa57f65e
-- title:
--   Mean square of semiprimes minus their model in short windows of squares
-- statement:
--   Let $B>0$ and $0<\varepsilon\le7/18$. There are $C>0$ and $X_0$ such that for all $X\ge X_0$, all $W$ with $Y^{5/8}\le W\le Y(\log X)^{-4B}$ where $Y=X^{7/12+\varepsilon/2}$, all $1\le q\le(\log X)^B$, every primitive Dirichlet character $\chi$ modulo $q$, and all $\delta>0$ with $Y^{3/5}\le\delta Y$ and $\delta\le W/Y$, the relative square energy of the coefficient $\mathbf 1_{\mathcal Q}(m)\chi(m)-[\chi=1](f_2(z_0,m)-1/\log m)$ is at most $CW^2(\log X)^{-4B}$.
-- source:
--   A. V. Kumchev and J. Y. Liu, Sums of primes and squares of primes in short intervals, 2007, arXiv:0801.0130, page 15

import Mathlib
import Definitions.hex_79.hex_3c.Def_LL_SemiprimeEnergy628_Y
import Definitions.hex_d0.hex_93.Def_LL_SemiprimeEnergy628_z0
import Definitions.hex_ea.hex_82.Def_LL_SemiprimeEnergy628_primeWindow
import Definitions.hex_89.hex_60.Def_LL_SemiprimeEnergy628_semiprimes
import Definitions.hex_68.hex_ca.Def_LL_SemiprimeEnergy628_windowY
import Definitions.hex_9a.hex_ed.Def_LL_SemiprimeEnergy628_f2Weight
import Definitions.hex_ce.hex_5e.Def_LL_SemiprimeEnergy628_squareWindow
import Definitions.hex_4b.hex_a1.Def_LL_SemiprimeEnergy628_blockSquareSemiprimeWeight
import Definitions.hex_ab.hex_ee.Def_LL_SemiprimeEnergy628_squareCharacterCoefficient
import Definitions.hex_e1.hex_1a.Def_LL_SemiprimeEnergy628_relativeSquareEnergy

namespace LL_SemiprimeEnergy628
theorem leaf_block_square_semiprime_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by sorry
end LL_SemiprimeEnergy628
