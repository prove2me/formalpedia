-- Prove2me | Theorems.hex_b3.hex_41.Thm_PPSLattice_pointAndPermute_cellChallenge_endpoints
-- name    : PPSLattice.pointAndPermute_cellChallenge_endpoints
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:46:21.218989+00:00
-- url     : https://prove2.me/theorems/b34193e8-a756-5f60-9925-3f741482c5de
-- title:
--   Exact real and simulated endpoints of the point-and-permute cell hybrids
-- statement:
--   For well-sized circuits and matching inputs, the zero cut gives the concrete real challenge distribution. Any cut past all gate rows gives exactly the designated simulator on the original circuit output.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, point-and-permute construction, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=12. Mission theorem https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_47.hex_4f.Def_PPSLattice_PointAndPermuteCellChallenge
open PPSLattice
set_option autoImplicit false

theorem PPSLattice.pointAndPermute_cellChallenge_endpoints (F : GarbRows.PRFFamily) (n s ell : ℕ) (raw x : QAlgorithms.Complexity.Str)
    (C : RestrictedDec.Circuit) (hx : x.length=ell) (he : 0 < ell) (hc : circSize C ≤ s) :
    GarbRows.cellChallenge F n s ell raw x C 0 = GarbRows.circuitLaw F n s ell raw C ∧
      ∀ cut : ℕ, 4*(FixedTopology.compile ell s C).1.length ≤ cut →
        GarbRows.cellChallenge F n s ell raw x C cut =
          GarbRows.simulatorLaw F n s ell raw x (C.eval x) := by
  sorry
