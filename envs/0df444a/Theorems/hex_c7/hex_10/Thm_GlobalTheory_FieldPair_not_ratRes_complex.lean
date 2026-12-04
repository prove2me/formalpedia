-- Prove2me | Theorems.hex_c7.hex_10.Thm_GlobalTheory_FieldPair_not_ratRes_complex
-- name    : GlobalTheory.FieldPair.not_ratRes_complex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:53:01.700903+00:00
-- url     : https://prove2.me/theorems/c7101583-bad6-522b-b6e0-39249f7346e4
-- title:
--   Field Pair: not rat Res complex
-- statement:
--   The Field Pair construction uses the not rat Res complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L175-L179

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

theorem GlobalTheory.FieldPair.not_ratRes_complex : ¬ RatRes (algebraMap ℝ ℂ) ⊤ := by sorry
