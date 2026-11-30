-- Prove2me | Theorems.hex_75.hex_ab.Thm_GlobalTheory_scale_one_le_a
-- name    : GlobalTheory.scale_one_le_a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:42:13.725191+00:00
-- url     : https://prove2.me/theorems/75ab69de-6ecb-5b0a-bac3-42a7727219e4
-- title:
--   Global Theory: scale one le a
-- statement:
--   The Global Theory construction uses the scale one le a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ScaleOneLeA.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ScaleOneLeA.lean#L9-L18

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScaleOneLeA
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

theorem GlobalTheory.scale_one_le_a (s : Scale) : 1 ≤ s.a := by sorry
