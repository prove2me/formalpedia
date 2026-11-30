-- Prove2me | Theorems.hex_ab.hex_61.Thm_GlobalTheory_SplitFlip_IsUnif_apow_eq
-- name    : GlobalTheory.SplitFlip.IsUnif.apow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:21.755734+00:00
-- url     : https://prove2.me/theorems/ab619eb5-3fc8-5b13-95dc-88ebf9d3ad52
-- title:
--   Is Unif: apow eq
-- statement:
--   The Is Unif construction uses the apow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L203-L206

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}

theorem GlobalTheory.SplitFlip.IsUnif.apow_eq {ϖ : kˣ} (hϖ : IsUnif ϖ) (z : ℂ) : apow ϖ z = (resCard k : ℂ) ^ (-z) := by sorry
