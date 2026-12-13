-- Prove2me | Theorems.hex_b9.hex_af.Thm_SP4Compression_homotopyGroup_pi_subsingleton_of_path
-- name    : SP4Compression.homotopyGroup_pi_subsingleton_of_path
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T13:14:11.407961+00:00
-- url     : https://prove2.me/theorems/b9af7a94-6aa1-54df-ac12-e66fc67ea98d
-- title:
--   Triviality of higher homotopy groups is independent of basepoint
-- statement:
--   Change of basepoint for higher homotopy groups. Let Y be a topological space, let y and y' be points of Y joined by a path p, and suppose the nth cubical homotopy group pi_n(Y, y) (defined as generalized n-loops modulo homotopy relative to the cube boundary) is trivial. Then pi_n(Y, y') is trivial as well. Classically this is the change-of-basepoint isomorphism pi_n(Y, y) equivalent to pi_n(Y, y') induced by p, obtained by dragging the basepoint of each loop along a collar of the cube boundary. Mathlib provides such an isomorphism only in degree one, via the fundamental group of the loop space, so the general statement is transplanted here.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Change of basepoint for higher homotopy groups (transplanted statement).

If the `n`th cubical homotopy group of `Y` at `y` is a singleton and `p : Path y y'` is a
path, then the `n`th cubical homotopy group at `y'` is also a singleton.  Classically this
is the change-of-basepoint isomorphism `πₙ(Y, y) ≃ πₙ(Y, y')` induced by `p`; Mathlib has
such an isomorphism only in degree one (`FundamentalGroup.fundamentalGroupMulEquivOfPath`)
and has no whisker/collar construction for generalized `n`-loops, so the statement is
transplanted here as an open goal. -/
theorem homotopyGroup_pi_subsingleton_of_path (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (n : ℕ)
    (h : Subsingleton (HomotopyGroup.Pi n Y y)) :
    Subsingleton (HomotopyGroup.Pi n Y y') := by
  sorry

end SP4Compression
