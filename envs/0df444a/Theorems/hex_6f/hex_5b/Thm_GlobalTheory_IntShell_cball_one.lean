-- Prove2me | Theorems.hex_6f.hex_5b.Thm_GlobalTheory_IntShell_cball_one
-- name    : GlobalTheory.IntShell.cball_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:54:51.486691+00:00
-- url     : https://prove2.me/theorems/6f5ba2bd-d65d-51a9-83a0-c079c28dc74e
-- title:
--   Int Shell: cball one
-- statement:
--   The Int Shell construction uses the cball one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAbsPowIntegersFinite.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAbsPowIntegersFinite.lean#L21-L22

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IntShell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IntShell.cball_one : cball (1 : kˣ) = (𝒪[k] : Set k) := by sorry
