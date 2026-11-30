-- Prove2me | Theorems.hex_69.hex_12.Thm_GlobalTheory_SplitFlip_exists_translates_eq_primFrame_lat
-- name    : GlobalTheory.SplitFlip.exists_translates_eq_primFrame_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:22:00.160387+00:00
-- url     : https://prove2.me/theorems/6912d6c9-ea0c-552d-ba49-c14c88043c58
-- title:
--   Split Flip: exists translates eq prim Frame lat
-- statement:
--   The Split Flip construction uses the exists translates eq prim Frame lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L228-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L228-L258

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

theorem GlobalTheory.SplitFlip.exists_translates_eq_primFrame_lat {ϖ : kˣ} (hϖ : IsUnif ϖ) (ν α : kˣ →* ℂˣ)
    (Λ : Submodule 𝒪[k] (D → k)) (a' : ℕ) :
    ∃ z : GL (Fin a') k →₀ ℂ,
      (z.sum fun g c => c • omB ν α g 1 ((matLat (Fin a') Λ : Set (Matrix (Fin a') D k)).indicator 1)) =
        {Y : Matrix (Fin a') D k | IsPrimFrame Λ Y}.indicator 1 ∧
      (z.sum fun _ c => c) = ∏ i ∈ Finset.range a',
        (1 - (resCard k : ℂ) ^ i * ((ν ϖ : ℂ) * (resCard k : ℂ) ^ (-(Fintype.card D : ℂ) / 2))) := by sorry
