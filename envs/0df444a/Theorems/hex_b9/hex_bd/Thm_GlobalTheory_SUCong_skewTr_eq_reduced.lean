-- Prove2me | Theorems.hex_b9.hex_bd.Thm_GlobalTheory_SUCong_skewTr_eq_reduced
-- name    : GlobalTheory.SUCong.skewTr_eq_reduced
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:08:58.409927+00:00
-- url     : https://prove2.me/theorems/b9bdaf57-813e-5115-a7c3-1658a95d0739
-- title:
--   SUCong: skew Tr eq reduced
-- statement:
--   The SUCong construction uses the skew Tr eq reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean#L31-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewTangentReduction.lean#L31-L95

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory.SUCongRed

theorem GlobalTheory.SUCong.skewTr_eq_reduced {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (τ : Res S ϖ →+* Res S ϖ) :
    ϖ ∈ S → (∀ s ∈ S, σ s ∈ S) → (∀ i j, H i j ∈ S) →
    (∀ a ∈ S, τ (red S ϖ a) = red S ϖ (σ a)) →
    skewTr S σ H ϖ = {Y : Matrix n n (Res S ϖ) | Formalism.UG.cT τ Y * H.map (red S ϖ) +
      H.map (red S ϖ) * Y = 0 ∧ Y.trace = 0} := by sorry
