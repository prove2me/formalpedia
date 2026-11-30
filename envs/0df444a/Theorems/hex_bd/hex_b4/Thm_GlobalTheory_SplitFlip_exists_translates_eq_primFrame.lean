-- Prove2me | Theorems.hex_bd.hex_b4.Thm_GlobalTheory_SplitFlip_exists_translates_eq_primFrame
-- name    : GlobalTheory.SplitFlip.exists_translates_eq_primFrame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:01:55.02427+00:00
-- url     : https://prove2.me/theorems/bdb488b7-69e0-5c80-9107-07f407d1a2e0
-- title:
--   Split Flip: exists translates eq prim Frame
-- statement:
--   The Split Flip construction uses the exists translates eq prim Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L260-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L260-L268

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
variable [Fintype D] [DecidableEq D]

theorem GlobalTheory.SplitFlip.exists_translates_eq_primFrame {ϖ : kˣ} (hϖ : IsUnif ϖ) (ν α : kˣ →* ℂˣ) (a' : ℕ) :
    ∃ z : GL (Fin a') k →₀ ℂ,
      (z.sum fun g c => c • omB ν α g 1 ((matLat (Fin a') (stdLat k D) : Set (Matrix (Fin a') D k)).indicator 1)) =
        {Y : Matrix (Fin a') D k | IsPrimFrame (stdLat k D) Y}.indicator 1 ∧
      (z.sum fun _ c => c) = ∏ i ∈ Finset.range a',
        (1 - (resCard k : ℂ) ^ i * ((ν ϖ : ℂ) * (resCard k : ℂ) ^ (-(Fintype.card D : ℂ) / 2))) ∧
      (‖(ν ϖ : ℂ)‖ = 1 → (a' : ℝ) - 1 < (Fintype.card D : ℝ) / 2 → (z.sum fun _ c => c) ≠ 0) := by sorry
