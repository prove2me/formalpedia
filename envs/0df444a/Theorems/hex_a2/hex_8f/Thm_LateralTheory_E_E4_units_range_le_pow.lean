-- Prove2me | Theorems.hex_a2.hex_8f.Thm_LateralTheory_E_E4_units_range_le_pow
-- name    : LateralTheory.E.E4.units_range_le_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:25:24.186618+00:00
-- url     : https://prove2.me/theorems/a28f72f2-cadd-5d97-a764-513e07cd26f3
-- title:
--   E4: units range le pow
-- statement:
--   The E4 construction uses the units range le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfA.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfA.lean#L8-L19

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.units_range_le_pow (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] :
    (Units.map (algebraMap k B).toMonoidHom).range ≤ (powMonoidHom q : Bˣ →* Bˣ).range := by sorry
