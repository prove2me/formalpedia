-- Prove2me | Theorems.hex_89.hex_41.Thm_LateralTheory_DivDb_TangentIndexDvd_ev_prod
-- name    : LateralTheory.DivDb.TangentIndexDvd.ev_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:49.466738+00:00
-- url     : https://prove2.me/theorems/89414d92-dc15-51b3-9d52-4043fc6b75c2
-- title:
--   Tangent Index Dvd: ev prod
-- statement:
--   The Tangent Index Dvd construction uses the ev prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L15-L17

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_31.hex_37.Def_Development_EtaleCohomology_DivisorCycles_TangentIndexDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.TangentIndexDvd
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.TangentIndexDvd.ev_prod {ι : Type} (s : Finset ι) (x : Mat C N) (q : ι → MP C N) :
    ev x (∏ c ∈ s, q c) = ∏ c ∈ s, ev x (q c) := by sorry
