-- Prove2me | Theorems.hex_94.hex_93.Thm_HlawkaSchatten_SchattenSharpness_commuting_pair_sum_cyclic_bound_four
-- name    : HlawkaSchatten.SchattenSharpness.commuting_pair_sum_cyclic_bound_four
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-18T00:25:30.844221+00:00
-- url     : https://prove2.me/theorems/9493ffdd-8ece-570d-9a58-a0c8377c9be1
-- title:
--   The sharp cyclic Hlawka bound when a pair sum commutes with all three summands
-- statement:
--   Let $p\ge4$ be real. Let $X,Y,Z$ be real symmetric endomorphisms of a finite-dimensional real inner product space. Suppose $XY=YX$ and $(X+Y)Z=Z(X+Y)$. Equivalently, the pair sum $X+Y$ commutes with all three inputs. No commutation of $Z$ with $X$ or $Y$ separately is required.
--
--   For $N=\|\cdot\|_{S_p}$, $T=X+Y+Z$ and $S=N(X)+N(Y)+N(Z)$, one has
--   $$
--    S-N(T)\le K_p\bigl(2S-N(X+Y)-N(X+Z)-N(Y+Z)\bigr),
--   $$
--   where $K_p$ is the cyclic constant of the matrix Hlawka mission. The result includes triples for which the total $T$ fails to commute with the summands.
-- source:
--   Application by Codex of the Prove2Me diagonal campaign (https://prove2.me/theorems/7fe6f02d-65e5-4c21-9796-c83889b29b9d) and Ravi Kumar and Raghu Meka, A Non-Commutative Binomial Theorem, Extensions, and Applications, Theorem 9 and the cubic comparison in Lemma 4, pp. 4–9, https://arxiv.org/pdf/2611.33774#page=8. General matrix mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8. Real symmetric target https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a.

import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.SchattenSharpness.commuting_pair_sum_cyclic_bound_four
    (p : ℝ) (hp : 4 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (X Y Z : H →ₗ[ℝ] H) (hX : X.IsSymmetric) (hY : Y.IsSymmetric) (hZ : Z.IsSymmetric)
    (hXY : Commute X Y) (hPZ : Commute (X+Y) Z) :
    tripleGap (schattenPNorm p : (H →ₗ[ℝ] H) → ℝ) X Y Z ≤
      cyclicConstant p * pairGapSum (schattenPNorm p : (H →ₗ[ℝ] H) → ℝ) X Y Z := by sorry
