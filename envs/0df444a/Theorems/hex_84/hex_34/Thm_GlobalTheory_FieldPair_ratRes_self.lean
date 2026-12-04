-- Prove2me | Theorems.hex_84.hex_34.Thm_GlobalTheory_FieldPair_ratRes_self
-- name    : GlobalTheory.FieldPair.ratRes_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:35.927832+00:00
-- url     : https://prove2.me/theorems/8434c805-8cf2-532e-9c3b-d4a486661286
-- title:
--   Field Pair: rat Res self
-- statement:
--   The Field Pair construction uses the rat Res self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L108-L110

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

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

theorem GlobalTheory.FieldPair.ratRes_self : _root_.GlobalTheory.FieldPair.RatRes (RingHom.id k) ⊤ := by sorry
