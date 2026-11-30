-- Prove2me | Theorems.hex_c8.hex_ef.Thm_GlobalTheory_HCEntries_aT_le
-- name    : GlobalTheory.HCEntries.aT_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:52:00.001341+00:00
-- url     : https://prove2.me/theorems/c8ef41d1-4a92-5a79-9fcf-3f1bbfa01cec
-- title:
--   HCEntries: a T le
-- statement:
--   The HCEntries construction uses the a T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L96-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L96-L105

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HCEntries
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.HCEntries.aT_le (L : SizeData₂ D) (t : D.host.TT) : (L.aT t : ℝ) ≤ 2 * L.sc.x * L.sc.b := by sorry
