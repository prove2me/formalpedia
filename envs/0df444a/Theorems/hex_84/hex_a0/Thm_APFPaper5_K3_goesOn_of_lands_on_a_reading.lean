-- Prove2me | Theorems.hex_84.hex_a0.Thm_APFPaper5_K3_goesOn_of_lands_on_a_reading
-- name    : APFPaper5.K3.goesOn_of_lands_on_a_reading
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T22:44:45.582205+00:00
-- url     : https://prove2.me/theorems/84a020cc-a134-4eee-95cb-14b32282c582
-- title:
--   Edge-specific admission-preserving maps permit onward moves
-- statement:
--   If each admitted edge lands at the image of its source under some map preserving all admitted edges, the relation satisfies GoesOn.
--
--   Publication scope: Keep hm, ha, injectivity and Finite N in their respective conclusions. Neither physical reading invariance nor identification of moves with re-readings follows from the declared inputs.
-- source:
--   ['C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/source/Theorems/Thm_APFPaper5_K3_undone_of_reading.lean:51 (source SHA256 34d43e9a2518b8c06cc7851cefb1e6dfe0a36b4f4c1a38f5f10761690020c5af; APFPaper5.K3.goesOn_of_lands_on_a_reading)', 'C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/reviews/rv2_v66_v22_review.json (SHA256 365ce42aeeada41fa76b7443fe2b5af6017c7fdeb2bb28169266b6dbba622948; modules[Theorems.Thm_APFPaper5_K3_undone_of_reading].declarations[APFPaper5.K3.goesOn_of_lands_on_a_reading])']

import Definitions.hex_96.hex_eb.Def_APFPaper5_K3_ReadingInvariance
import Theorems.hex_e8.hex_1b.Thm_APFPaper5_K3_undone_of_erases_nothing_and_goes_on
import Theorems.hex_90.hex_30.Thm_APFPaper5_K3_undone_of_each_kind
import Theorems.hex_bf.hex_ba.Thm_APFPaper5_K3_undoneWhereItLands_of_turnsLoseNothing
import Theorems.hex_8c.hex_76.Thm_APFPaper5_K3_erasing_is_not_undone
import Theorems.hex_44.hex_77.Thm_APFPaper5_K3_one_way_is_not_undone
import Theorems.hex_da.hex_75.Thm_APFPaper5_K3_endless_is_not_undone

set_option autoImplicit false
namespace APFPaper5.K3
end APFPaper5.K3
open APFPaper5.K3
universe u

theorem APFPaper5.K3.goesOn_of_lands_on_a_reading {N : Type u} (mv : N → N → Prop)
    (h : ∀ a b : N, mv a b →
      ∃ sigma : N → N, (∀ c d : N, mv c d → mv (sigma c) (sigma d)) ∧ sigma a = b) :
    GoesOn mv := by sorry
