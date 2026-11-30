-- Prove2me | Theorems.hex_88.hex_58.Thm_LateralTheory_E_E4_mem_range_of_isIntegral
-- name    : LateralTheory.E.E4.mem_range_of_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:40.299425+00:00
-- url     : https://prove2.me/theorems/8858c218-bc07-50a2-8d2b-33e5cd654dfc
-- title:
--   E4: mem range of is Integral
-- statement:
--   The E4 construction uses the mem range of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L5-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L5-L12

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

theorem LateralTheory.E.E4.mem_range_of_isIntegral {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] {x : B} (hx : IsIntegral k x) : x ∈ Set.range (algebraMap k B) := by sorry
