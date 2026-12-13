-- Prove2me | Theorems.hex_4e.hex_81.Thm_SP4Compression_homotopyGroup_pi_subsingleton_of_path_ge2
-- name    : SP4Compression.homotopyGroup_pi_subsingleton_of_path_ge2
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T15:16:53.424635+00:00
-- url     : https://prove2.me/theorems/4e818a23-b32c-595e-ad85-6555c7422e5f
-- title:
--   Triviality of pi_{k+2} is independent of basepoint
-- statement:
--   Change of basepoint for homotopy groups in degree at least two. Let Y be a topological space, y and y' points joined by a path p, and suppose the k+2-th cubical homotopy group pi_{k+2}(Y, y) is trivial. Then pi_{k+2}(Y, y') is trivial. Mathlib provides change-of-basepoint isomorphisms in degrees zero and one, but has no whisker or collar construction on generalized n-loops for n at least two, so the statement is transplanted here as an open goal.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Change of basepoint for higher homotopy groups in degree ≥ 2 (transplanted statement).

This is the genuinely missing piece of basepoint change: in degrees 0 and 1 Mathlib already
provides the isomorphisms `pi0EquivZerothHomotopy` and `pi1MulEquivFundamentalGroup` composed
with `fundamentalGroupMulEquivOfPath`, so triviality transfers along a path there.  For degree
`k + 2` Mathlib has no whisker/collar construction on generalized `n`-loops, hence no
change-of-basepoint isomorphism `π_{k+2}(Y, y) ≃ π_{k+2}(Y, y')`; the statement is transplanted
here as an open goal. -/
theorem homotopyGroup_pi_subsingleton_of_path_ge2 (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (k : ℕ)
    (h : Subsingleton (HomotopyGroup.Pi (k + 2) Y y)) :
    Subsingleton (HomotopyGroup.Pi (k + 2) Y y') := by
  sorry

end SP4Compression
