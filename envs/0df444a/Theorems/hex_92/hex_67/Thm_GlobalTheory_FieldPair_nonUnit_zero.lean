-- Prove2me | Theorems.hex_92.hex_67.Thm_GlobalTheory_FieldPair_nonUnit_zero
-- name    : GlobalTheory.FieldPair.nonUnit_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:33.178873+00:00
-- url     : https://prove2.me/theorems/9267e897-6dcb-5f1d-bb47-8760b020f83f
-- title:
--   Field Pair: non Unit zero
-- statement:
--   The Field Pair construction uses the non Unit zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L79-L80

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
set_option autoImplicit false
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.nonUnit_zero (R : Subring K) : _root_.GlobalTheory.FieldPair.NonUnit R 0 := by sorry
