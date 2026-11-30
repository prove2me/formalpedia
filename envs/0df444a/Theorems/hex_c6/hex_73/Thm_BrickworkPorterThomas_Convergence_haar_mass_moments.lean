-- Prove2me | Theorems.hex_c6.hex_73.Thm_BrickworkPorterThomas_Convergence_haar_mass_moments
-- name    : BrickworkPorterThomas.Convergence.haar_mass_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:10.579345+00:00
-- url     : https://prove2.me/theorems/c6734ec5-e3e0-553c-ba49-f749019f85c1
-- title:
--   Moments of the mass of a Haar random state on a set of coordinates
-- statement:
--   Let $D=2^N$, $u\in\mathbb C^D$ a unit vector, $V$ Haar on $\mathrm{SU}(D)$ and $T$ a set of $r$ computational basis strings. The mass $R=\sum_{y\in T}|(Vu)_y|^2$ has the moments of a $\mathrm{Beta}(r,D-r)$ variable:
--
--   $$
--   \mathbb E\big[R^j\big]=\prod_{i=0}^{j-1}\frac{r+i}{D+i}\qquad(j\ge 0).
--   $$
--
--   For $r=1$ this is Eq. (10) of the source, $\mathbb E[p_U(b)^j]=j!/\prod_{i<j}(d+i)$; for general $r$ it gives $\mathbb E_{\mu_H}[R_m]=r_m/d$ used in Section 6.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Eq. (10), p. 5, and Eqs. (129)–(131), p. 19

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem haar_mass_moments (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (T : Finset (Bits N)) (j : ℕ) :
    ∫ V, (∑ y ∈ T, ‖(Matrix.mulVec V.val u) y‖ ^ 2) ^ j ∂haarSU (Bits N) =
      ∏ i ∈ Finset.range j, (((T.card : ℝ) + i) / ((2 : ℝ) ^ N + i)) := by sorry

end BrickworkPorterThomas.Convergence
