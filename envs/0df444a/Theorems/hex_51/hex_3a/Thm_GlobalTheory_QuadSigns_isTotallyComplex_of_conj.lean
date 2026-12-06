-- Prove2me | Theorems.hex_51.hex_3a.Thm_GlobalTheory_QuadSigns_isTotallyComplex_of_conj
-- name    : GlobalTheory.QuadSigns.isTotallyComplex_of_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:04:36.018799+00:00
-- url     : https://prove2.me/theorems/513a4f38-a6fb-5af6-8094-54e654ecf7bb
-- title:
--   Quad Signs: is Totally Complex of conj
-- statement:
--   The Quad Signs construction uses the is Totally Complex of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean#L20-L25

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

theorem GlobalTheory.QuadSigns.isTotallyComplex_of_conj (σ : L →+* L) (hσ : σ ≠ RingHom.id L)
    (hc : ∀ (φ : L →+* ℂ) (x : L), φ (σ x) = (starRingEnd ℂ) (φ x)) : IsTotallyComplex L := by sorry
