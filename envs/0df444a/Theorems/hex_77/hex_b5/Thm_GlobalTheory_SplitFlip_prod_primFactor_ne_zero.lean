-- Prove2me | Theorems.hex_77.hex_b5.Thm_GlobalTheory_SplitFlip_prod_primFactor_ne_zero
-- name    : GlobalTheory.SplitFlip.prod_primFactor_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:22:04.215263+00:00
-- url     : https://prove2.me/theorems/77b5106a-ced7-5ca7-a1f1-a67848363412
-- title:
--   Split Flip: prod prim Factor ne zero
-- statement:
--   The Split Flip construction uses the prod prim Factor ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L213-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L213-L224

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

theorem GlobalTheory.SplitFlip.prod_primFactor_ne_zero {c : ℂ} (hc : ‖c‖ = 1) {a' d : ℕ} (h : (a' : ℝ) - 1 < (d : ℝ) / 2) :
    ∏ i ∈ Finset.range a', (1 - (resCard k : ℂ) ^ i * (c * (resCard k : ℂ) ^ (-(d : ℂ) / 2))) ≠ 0 := by sorry
