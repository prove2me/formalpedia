-- Prove2me | Theorems.hex_7d.hex_77.Thm_LateralTheory_DivDb_TangentIndexDvd_ev_mul
-- name    : LateralTheory.DivDb.TangentIndexDvd.ev_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:24.782114+00:00
-- url     : https://prove2.me/theorems/7d7793f4-f935-531e-95e8-b621f7c41f4c
-- title:
--   Tangent Index Dvd: ev mul
-- statement:
--   The Tangent Index Dvd construction uses the ev mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L12-L13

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

theorem LateralTheory.DivDb.TangentIndexDvd.ev_mul (x : Mat C N) (f g : MP C N) : ev x (f * g) = ev x f * ev x g := by sorry
