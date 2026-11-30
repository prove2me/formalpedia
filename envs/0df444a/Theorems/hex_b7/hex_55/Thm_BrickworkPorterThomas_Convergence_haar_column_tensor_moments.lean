-- Prove2me | Theorems.hex_b7.hex_55.Thm_BrickworkPorterThomas_Convergence_haar_column_tensor_moments
-- name    : BrickworkPorterThomas.Convergence.haar_column_tensor_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:13.991527+00:00
-- url     : https://prove2.me/theorems/b7555785-01e1-57fa-bc11-3c44c3ccdb5f
-- title:
--   Tensor moments of a Haar random state
-- statement:
--   Let $N\ge 0$, $D=2^N$, let $u\in\mathbb C^D$ be a unit vector and let $V$ be Haar distributed on $\mathrm{SU}(D)$, so that $\psi=Vu$ is a Haar random state. For $j\ge 0$ and multi-indices $x,y\in(\{0,1\}^N)^j$,
--
--   $$
--   \mathbb E\Big[\prod_{a=1}^{j}\psi_{x_a}\overline{\psi_{y_a}}\Big]=\frac{\#\{\pi\in S_j:\ x_a=y_{\pi(a)}\ \forall a\}}{\prod_{i=0}^{j-1}(D+i)} .
--   $$
--
--   Equivalently $\mathbb E[(\psi\psi^\dagger)^{\otimes j}]=\frac{1}{\prod_{i<j}(D+i)}\sum_{\pi\in S_j}P_\pi$, the permutation-operator formula (Eq. (132) of the source).
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Eq. (10), p. 5, and Eq. (132), p. 19

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem haar_column_tensor_moments (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (j : ℕ) (x y : Fin j → Bits N) :
    ∫ V, ∏ a, (Matrix.mulVec V.val u) (x a) * star ((Matrix.mulVec V.val u) (y a)) ∂haarSU (Bits N) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin j) => ∀ a, x a = y (π a)).card : ℂ) /
        ∏ i : Fin j, ((2 : ℂ) ^ N + (i : ℕ)) := by sorry

end BrickworkPorterThomas.Convergence
