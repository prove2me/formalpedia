-- Prove2me | Theorems.hex_85.hex_85.Thm_LateralTheory_DivDb_TangentIndexDvd_subset_zcl
-- name    : LateralTheory.DivDb.TangentIndexDvd.subset_zcl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:55.417503+00:00
-- url     : https://prove2.me/theorems/8585fbc3-f132-512e-840a-b2f8db6cf7e0
-- title:
--   Tangent Index Dvd: subset zcl
-- statement:
--   The Tangent Index Dvd construction uses the subset zcl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentIndexDvd.lean#L10-L10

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

theorem LateralTheory.DivDb.TangentIndexDvd.subset_zcl (S : Set (Mat C N)) : S ⊆ Zcl S := by sorry
