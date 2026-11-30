-- Prove2me | Theorems.hex_75.hex_71.Thm_GlobalTheory_HCEntries_one_le_n
-- name    : GlobalTheory.HCEntries.one_le_n
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:18:19.798369+00:00
-- url     : https://prove2.me/theorems/75715372-5c8a-4219-a977-ecb674647ecd
-- title:
--   HCEntries: one le n
-- statement:
--   The HCEntries construction uses the one le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L22-L24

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

theorem GlobalTheory.HCEntries.one_le_n (D : D7) : (1 : ℝ) ≤ D.R.n := by sorry
