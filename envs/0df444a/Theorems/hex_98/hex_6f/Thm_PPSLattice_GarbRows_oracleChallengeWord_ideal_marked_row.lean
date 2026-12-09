-- Prove2me | Theorems.hex_98.hex_6f.Thm_PPSLattice_GarbRows_oracleChallengeWord_ideal_marked_row
-- name    : PPSLattice.GarbRows.oracleChallengeWord_ideal_marked_row
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T02:15:49.497671+00:00
-- url     : https://prove2.me/theorems/986fdd12-dcf8-59b6-8b8b-e12bc65aa3b1
-- title:
--   Exact ideal marked-row transition for a fixed garbling transcript
-- statement:
--   After fixing the other pad values and replacement rows, a uniform hidden pad in the marked inactive row gives the same observable challenge law as an independent uniform replacement label at the next cut.
-- source:
--   WW24, point-and-permute garbling in Definition 4.1 and Theorem 4.2. Formal continuation of PPSLattice.pointAndPermute_cellChallenge_endpoints.

import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
open QAlgorithms.Complexity PPSLattice PPSLattice.GarbRows
set_option autoImplicit false

theorem PPSLattice.GarbRows.oracleChallengeWord_ideal_marked_row {β : Type} {n : ℕ}
    (F : PRFFunction n) (nonce : Str) (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (outs : List ℕ) (j : ℕ) (hidden : Bool)
    (O : Str → Label (n+1)) (R : Fin gs.length → Table (n+1))
    (i : Fin gs.length) (r : Row) (port : Bool)
    (hHit : portKeyAt K gs i r port = (j,hidden)) (hInactive : r ≠ activeRowAt K start gs i)
    (observe : Str → PMF β) :
    ((PMF.uniformOfFintype (Label (n+1))).bind fun v =>
      observe (oracleChallengeWord F nonce K start gs outs j hidden
        (Function.update O (padAddress nonce i.val r port) v) (cellNumber i.val r) R)) =
    ((PMF.uniformOfFintype (Label (n+1))).bind fun v =>
      observe (oracleChallengeWord F nonce K start gs outs j hidden O (cellNumber i.val r+1)
        (fun q t => if q=i ∧ t=r then v else R q t))) := by sorry
