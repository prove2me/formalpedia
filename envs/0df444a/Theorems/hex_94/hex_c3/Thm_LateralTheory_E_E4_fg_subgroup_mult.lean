-- Prove2me | Theorems.hex_94.hex_c3.Thm_LateralTheory_E_E4_fg_subgroup_mult
-- name    : LateralTheory.E.E4.fg_subgroup_mult
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:39.151019+00:00
-- url     : https://prove2.me/theorems/94c3332f-5531-5ada-b64e-8ee45d6f0daf
-- title:
--   E4: fg subgroup mult
-- statement:
--   The E4 construction uses the fg subgroup mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L14-L19

import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.fg_subgroup_mult (n : ℕ) (H : Subgroup (Multiplicative (Fin n → ℤ))) : Group.FG H := by sorry
