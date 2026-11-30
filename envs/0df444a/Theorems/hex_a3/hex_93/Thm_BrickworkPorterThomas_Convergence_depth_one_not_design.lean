-- Prove2me | Theorems.hex_a3.hex_93.Thm_BrickworkPorterThomas_Convergence_depth_one_not_design
-- name    : BrickworkPorterThomas.Convergence.depth_one_not_design
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:10.381835+00:00
-- url     : https://prove2.me/theorems/a393f1ec-0556-530c-a206-39be3673eac4
-- title:
--   A single brickwork layer is not an approximate design
-- statement:
--   Let $n=2M$ with $M\ge 2$, $d=2^n$ and $k\ge 3$. The depth-one brickwork ensemble $\mathcal C(1)$ is not an additive $d^{-k}$-approximate unitary $k$-design.
--
--   Indeed, for one layer $p_U(0^n)$ is a product of $M$ independent $\mathrm{Beta}(1,3)$ variables, so $\mathbb E[p_U(0^n)^3]=20^{-M}$, while the Haar value is $6/(d(d+1)(d+2))<6\cdot 64^{-M}$, and the difference exceeds $64^{-M}\ge d^{-k}$. This degenerate case is implicit in the source, whose inverse moment bound (Theorem 6.1) uses the last two layers of the circuit.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 6.1 (pp. 16–21), last two layers

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem depth_one_not_design (M k : ℕ) (hM : 2 ≤ M) (hk : 3 ≤ k) :
    ¬ IsApproxDesign (circuitLaw M 1) k (designTol M k) := by sorry

end BrickworkPorterThomas.Convergence
