-- Prove2me | Theorems.hex_a3.hex_2e.Thm_GlobalTheory_rpow_le_exp_rpow_eventually
-- name    : GlobalTheory.rpow_le_exp_rpow_eventually
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:44.618199+00:00
-- url     : https://prove2.me/theorems/a32e1e4c-94e2-580f-8b87-db2eed6e21f2
-- title:
--   Global Theory: rpow le exp rpow eventually
-- statement:
--   The Global Theory construction uses the rpow le exp rpow eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RpowLeExpRpowEventually.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RpowLeExpRpowEventually.lean#L8-L16

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_0a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RpowLeExpRpowEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.rpow_le_exp_rpow_eventually {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∃ x0 : ℝ, ∀ x ≥ x0, x ^ c ≤ Real.exp (x ^ ε) := by sorry
