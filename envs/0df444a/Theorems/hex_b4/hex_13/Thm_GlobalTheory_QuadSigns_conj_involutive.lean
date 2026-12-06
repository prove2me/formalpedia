-- Prove2me | Theorems.hex_b4.hex_13.Thm_GlobalTheory_QuadSigns_conj_involutive
-- name    : GlobalTheory.QuadSigns.conj_involutive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:03:50.3873+00:00
-- url     : https://prove2.me/theorems/b413eb90-2513-558b-98cc-f21be1cbbcd4
-- title:
--   Quad Signs: conj involutive
-- statement:
--   The Quad Signs construction uses the conj involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean#L14-L18

import Mathlib
import Definitions.hex_dd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIffEtaProd
import Definitions.hex_a9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementNegativeAtTwoEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QuadSigns
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.QuadSigns.conj_involutive (σ : L →+* L)
    (hc : ∀ (φ : L →+* ℂ) (x : L), φ (σ x) = (starRingEnd ℂ) (φ x)) (x : L) : σ (σ x) = x := by sorry
