-- Prove2me | Theorems.hex_8e.hex_a0.Thm_APFB02_hold_erases_nothing_where_it_runs
-- name    : APFB02.hold_erases_nothing_where_it_runs
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T22:40:52.043748+00:00
-- url     : https://prove2.me/theorems/8ea03cff-1aa9-4078-a003-6b80dde278a8
-- title:
--   The covered move does not merge starting places
-- statement:
--   Under finite raw-state separation and StillHeldAfterOn, two admitted edges with the same destination have the same source.
--
--   Publication scope: hsep identifies RAW states, stronger than equality of continuation profiles. Finite D and partial image coverage are supplied. The total function h with predicate runs is not an original execution certificate.
-- source:
--   ['C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/source/Theorems/Thm_APFB02_hold_runs_everywhere.lean:79 (source SHA256 699e887b86e91508f1740a70597685926a229336bfb32e6a293fd0826bc57e4b; APFB02.hold_erases_nothing_where_it_runs)', 'C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/reviews/rv2_v66_v22_review.json (SHA256 365ce42aeeada41fa76b7443fe2b5af6017c7fdeb2bb28169266b6dbba622948; modules[Theorems.Thm_APFB02_hold_runs_everywhere].declarations[APFB02.hold_erases_nothing_where_it_runs])']

import Definitions.hex_5d.hex_ff.Def_APFB02_HoldWhereItRuns
import Theorems.hex_e8.hex_1b.Thm_APFPaper5_K3_undone_of_erases_nothing_and_goes_on
import Theorems.hex_90.hex_30.Thm_APFPaper5_K3_undone_of_each_kind
import Theorems.hex_bf.hex_ba.Thm_APFPaper5_K3_undoneWhereItLands_of_turnsLoseNothing
import Theorems.hex_8c.hex_76.Thm_APFPaper5_K3_erasing_is_not_undone
import Theorems.hex_44.hex_77.Thm_APFPaper5_K3_one_way_is_not_undone
import Theorems.hex_da.hex_75.Thm_APFPaper5_K3_endless_is_not_undone
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
open APFPaper5.K3

namespace APFB02
end APFB02
open APFB02

theorem APFB02.hold_erases_nothing_where_it_runs {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (runs : X → Prop) (h : X → X)
    (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) : ErasesNothing (fun u v : X => runs u ∧ v = h u) := by sorry
