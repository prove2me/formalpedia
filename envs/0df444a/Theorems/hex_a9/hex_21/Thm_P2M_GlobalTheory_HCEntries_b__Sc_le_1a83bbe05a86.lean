-- Prove2me | Theorems.hex_a9.hex_21.Thm_P2M_GlobalTheory_HCEntries_b__Sc_le_1a83bbe05a86
-- name    : P2M_GlobalTheory_HCEntries_b__Sc_le_1a83bbe05a86
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:14:39.586667+00:00
-- url     : https://prove2.me/theorems/a92182f7-eb71-4991-8e45-9e3d5105abab
-- title:
--   P2 M Global Theory HCEntries b  Sc le 1a83bbe05a86: P2 M Global Theory HCEntries b  Sc le 1a83bbe05a86
-- statement:
--   The P2 M Global Theory HCEntries b  Sc le 1a83bbe05a86 construction uses the P2 M Global Theory HCEntries b  Sc le 1a83bbe05a86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L50-L74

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

theorem P2M_GlobalTheory_HCEntries_b__Sc_le_1a83bbe05a86 (h : SizeLstar L) : L.sc.b' + L.Sc ≤ L.sc.b := by sorry

alias «GlobalTheory».«HCEntries».«b'_Sc_le» := P2M_GlobalTheory_HCEntries_b__Sc_le_1a83bbe05a86
