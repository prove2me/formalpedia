-- Prove2me | Theorems.hex_a4.hex_8d.Thm_GlobalTheory_SplitFlip_isPrimFrame_iff
-- name    : GlobalTheory.SplitFlip.isPrimFrame_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:51:46.263365+00:00
-- url     : https://prove2.me/theorems/a48d4e75-4ee1-4014-b72d-e937cd506ba3
-- title:
--   Split Flip: is Prim Frame iff
-- statement:
--   The Split Flip construction uses the is Prim Frame iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L42-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatesEqPrimFrameLat.lean#L42-L68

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

theorem GlobalTheory.SplitFlip.isPrimFrame_iff [Fintype D] {A : Type*} [Fintype A] {Λ : Submodule 𝒪[k] (D → k)} {Y : Matrix A D k} :
    IsPrimFrame Λ Y ↔ Y ∈ matLat A Λ ∧ ∀ c : A → k, c ᵥ* Y ∈ Λ → ∀ i, c i ∈ 𝒪[k] := by sorry
