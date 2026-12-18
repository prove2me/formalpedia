-- Prove2me | Theorems.hex_53.hex_9e.Thm_QCircuitGrowth_sec2_zero_set_null
-- name    : QCircuitGrowth.sec2_zero_set_null
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:00.530931+00:00
-- url     : https://prove2.me/theorems/539e17ce-9ebd-5390-a821-984a94dc7a57
-- title:
--   Section II — a polynomial not identically zero on $SU(4)^m$ has a Haar-null zero set
-- statement:
--   Let $m\ge0$ and let $p$ be a real polynomial in the $32m$ real coordinates of $SU(4)^m$ (the real and imaginary parts of the entries of $m$ matrices in $SU(4)$). If $p$ is not identically zero on $SU(4)^m$, then its zero set
--
--   $$\{x\in SU(4)^m : p(x)=0\}$$
--
--   has measure zero for the Haar probability measure on $SU(4)^m$.
--
--   In the first proof this is applied to $p\circ F_{k+1}$, where $p$ vanishes on $U^B(k)$ but not at some point of $U^B(k+1)$.
--
--   Differences from the source:
--   - reading: 'p ∘ F_{k+1} being a nonzero polynomial on SU(4)^{(k+1)|B|}, its zero point set must have zero measure' → every real polynomial in the 32m real coordinates of SU(4)^m that is not identically zero on SU(4)^m has a Haar-null zero set; reason: the sentence invokes this general fact for the polynomial p ∘ F_{k+1}; 'nonzero on SU(4)^m' means not identically zero as a function there (a polynomial in the ideal of SU(4)^m vanishes on it)
--   - reading: 'zero measure' / 'almost all x' on SU(4)^m (measure not named) → the Haar probability measure on SU(4)^m: product of m normalized Haar measures on SU(4); reason: the random circuits draw each two-qubit gate from SU(4); Haar measure is the standard law, and the null sets are the same for every measure with a smooth positive density
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section II, p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

open MeasureTheory

namespace QCircuitGrowth

/-- Section II (arXiv:2205.05668v1, p. 1): the zero set of a real polynomial in the real coordinates
of `SU(4)^m` that is not identically zero on `SU(4)^m` has Haar measure zero. -/
theorem sec2_zero_set_null (m : ℕ) (p : MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ)
    (hp : ∃ x : Config m, MvPolynomial.eval (configCoord x) p ≠ 0) :
    haarProd m {x | MvPolynomial.eval (configCoord x) p = 0} = 0 := by sorry

end QCircuitGrowth
