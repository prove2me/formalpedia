-- Prove2me | Theorems.hex_7a.hex_a1.Thm_GlobalTheory_IntTerm_isFrame_spFrame
-- name    : GlobalTheory.IntTerm.isFrame_spFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:13:15.715551+00:00
-- url     : https://prove2.me/theorems/7aa145fb-7e75-51b6-bbc2-d19e94eb564b
-- title:
--   Int Term: is Frame sp Frame
-- statement:
--   The Int Term construction uses the is Frame sp Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L457-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L457-L479

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem GlobalTheory.IntTerm.isFrame_spFrame (S : Spaces R F E) {c : E} (hc : c ≠ 0) :
    IsFrame (starRingEnd E) (S.Y 0).gram (c * star c * S.T) (spFrame S c) := by sorry
