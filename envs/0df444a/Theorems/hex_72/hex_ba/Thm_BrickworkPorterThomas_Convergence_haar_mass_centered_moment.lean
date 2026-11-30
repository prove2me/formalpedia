-- Prove2me | Theorems.hex_72.hex_ba.Thm_BrickworkPorterThomas_Convergence_haar_mass_centered_moment
-- name    : BrickworkPorterThomas.Convergence.haar_mass_centered_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:04.384971+00:00
-- url     : https://prove2.me/theorems/72ba5286-a7cd-5e12-a1b3-cea534e5074e
-- title:
--   Centered moments of the Haar mass on a set of strings
-- statement:
--   Let $D=2^N$, $T$ a set of $r$ computational basis strings, and $R=\sum_{y\in T}|\langle y|U|0^N\rangle|^2$ for $U$ Haar on $\mathrm{SU}(D)$. For every even $k\ge 2$,
--
--   $$
--   \mathbb E\Big[\Big(R-\frac rD\Big)^k\Big]\le\frac{k!\,r^{k/2}}{2D^k}.
--   $$
--
--   This is Eq. (137) of the source: by the permutation formula for Haar moments, only fixed-point-free permutations contribute, each contributes at most $r^{\ell(\sigma)}\le r^{k/2}$, and there are at most $k!/2$ of them.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Eqs. (131)–(137), pp. 19–20

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem haar_mass_centered_moment (N : ℕ) (T : Finset (Bits N)) (k : ℕ) (hk : 2 ≤ k)
    (hke : Even k) :
    ∫ U, (∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 - (T.card : ℝ) / 2 ^ N) ^ k ∂haarLaw N ≤
      (k.factorial : ℝ) * (T.card : ℝ) ^ (k / 2) / (2 * ((2 : ℝ) ^ N) ^ k) := by sorry

end BrickworkPorterThomas.Convergence
