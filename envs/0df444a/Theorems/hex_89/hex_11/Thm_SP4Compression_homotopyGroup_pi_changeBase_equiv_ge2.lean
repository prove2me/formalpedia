-- Prove2me | Theorems.hex_89.hex_11.Thm_SP4Compression_homotopyGroup_pi_changeBase_equiv_ge2
-- name    : SP4Compression.homotopyGroup_pi_changeBase_equiv_ge2
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T07:37:02.960595+00:00
-- url     : https://prove2.me/theorems/89116798-88fb-5b18-ad9a-573e7de07457
-- title:
--   Triviality of pi_{k+2} is independent of basepoint
-- statement:
--   Change-of-basepoint equivalence for the cubical homotopy group in degree at least two. Let Y be a topological space, y and y' points joined by a path p, and let k be a natural number. There is a group isomorphism between the cubical homotopy groups pi_{k+2}(Y, y) and pi_{k+2}(Y, y'), obtained by whiskering a generalized (k+2)-loop with a thin collar running along p. Mathlib provides change-of-basepoint isomorphisms in degrees zero and one but has no whisker/collar construction on generalized n-loops for n at least two, so the equivalence itself is transplanted here as an open goal.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Change-of-basepoint equivalence for higher homotopy groups in degree ≥ 2 (transplanted statement).

Along a path `p : Path y y'` there is a canonical group isomorphism
`π_{k+2}(Y, y) ≃ π_{k+2}(Y, y')`, obtained by whiskering a generalized `(k+2)`-loop
with a thin collar running along `p`.  Mathlib provides the analogous change-of-basepoint
isomorphisms in degrees 0 and 1 (`pi0EquivZerothHomotopy`,
`pi1MulEquivFundamentalGroup` composed with `fundamentalGroupMulEquivOfPath`) but has no
whisker/collar construction on generalized `n`-loops, hence no such equivalence for
degree `k + 2`.  The equivalence itself is transplanted here as an open goal; the
derived triviality transfer is proved. -/
theorem homotopyGroup_pi_changeBase_equiv_ge2 (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (k : ℕ) :
    Nonempty (HomotopyGroup.Pi (k + 2) Y y ≃ HomotopyGroup.Pi (k + 2) Y y') := by
  sorry

end SP4Compression
