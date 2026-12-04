-- Prove2me | Theorems.hex_5e.hex_5f.Thm_GlobalTheory_FieldPair_nonUnit_coe_iff
-- name    : GlobalTheory.FieldPair.nonUnit_coe_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:52:55.542341+00:00
-- url     : https://prove2.me/theorems/5e5fc3ba-8239-5556-9122-c178d2aef3ec
-- title:
--   Field Pair: non Unit coe iff
-- statement:
--   The Field Pair construction uses the non Unit coe iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L12-L23

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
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

theorem GlobalTheory.FieldPair.nonUnit_coe_iff {R : Subring K} (x : R) : NonUnit R (x : K) ↔ ¬ IsUnit x := by sorry
