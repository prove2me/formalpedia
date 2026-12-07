-- Prove2me | Theorems.hex_71.hex_7f.Thm_IncompatRoI_identity_tightness
-- name    : IncompatRoI.identity_tightness
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:36.721778+00:00
-- url     : https://prove2.me/theorems/717f1f4c-f966-50d2-a7c5-95e74b5b77b4
-- title:
--   Section 4.1 — identity channels attain the upper bound of (3); the lower bound is strict
-- statement:
--   Let $A$ be a $d$-dimensional system and $n\ge2$. For the $n$ identity channels $\{\mathrm{id}_{A\to A_i}\}_{i=1}^n$:
--   1. the upper bound of Eq. (3) is attained,
--   $$E(\{\mathrm{id}_{A\to A_i}\})=\frac{2nR(\{\mathrm{id}_{A\to A_i}\})}{1+R(\{\mathrm{id}_{A\to A_i}\})};$$
--   2. if $d\ge2$, the lower bound of Eq. (3) is strict: $2R(\{\mathrm{id}_{A\to A_i}\})<E(\{\mathrm{id}_{A\to A_i}\})$.
--
--   So the upper bound of Theorem 1 cannot be improved, while the lower bound has a gap for identity channels.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: A d-dimensional, A_i systems of the same dimension as A → every A_i is a copy of A (the family `idFamily A n`), d = `Fintype.card A`; reason: a system of dimension d is determined up to isomorphism by d, and id_{A→A_i} is the identity under that identification
--   - encoding: R and E defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - reading: "strictly smaller" (no range stated) → strict inequality under d ≥ 2 (and n ≥ 2); reason: at d = 1 both sides are 0, so strictness needs d ≥ 2; the paper's closed forms give 2(n−1)(d−1)/(n+d−1) < 2(n−1)(d−1)/d exactly when (n−1)(d−1) > 0
-- source:
--   arXiv:2605.11924v3, Section 4.1, tightness of the bounds in Eq. (3) for identity channels, p. 6

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Section 4.1, tightness of the bounds in Eq. (3) for identity
channels**, p. 6. For `n ≥ 2` identity channels on a `d`-dimensional system, the upper bound of
Eq. (3) is attained, `E = 2nR/(1 + R)`, and for `d ≥ 2` the lower bound is strict, `2R < E`. -/
theorem identity_tightness (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ)
    (hn : 2 ≤ n) :
    minTotalError (idFamily A n) =
        2 * (n : ℝ) * RoI (idFamily A n) / (1 + RoI (idFamily A n)) ∧
      (2 ≤ Fintype.card A → 2 * RoI (idFamily A n) < minTotalError (idFamily A n)) := by sorry

end IncompatRoI
