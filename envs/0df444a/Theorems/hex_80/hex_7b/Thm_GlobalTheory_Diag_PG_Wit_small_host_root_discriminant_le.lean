-- Prove2me | Theorems.hex_80.hex_7b.Thm_GlobalTheory_Diag_PG_Wit_small_host_root_discriminant_le
-- name    : GlobalTheory.Diag.PG.Wit.small_host_root_discriminant_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:33:06.971268+00:00
-- url     : https://prove2.me/theorems/807b240f-5cf1-5fb1-a950-e0a40fef175c
-- title:
--   Wit: small host root discriminant le
-- statement:
--   The Wit construction uses the small host root discriminant le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L491-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L491-L499

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}

theorem GlobalTheory.Diag.PG.Wit.small_host_root_discriminant_le : H1.v ≤ 4096 := by sorry
