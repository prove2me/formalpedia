-- Prove2me | Theorems.hex_4e.hex_23.Thm_GlobalTheory_KZ_ValAt_ord_eq
-- name    : GlobalTheory.KZ.ValAt.ord_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:19.06239+00:00
-- url     : https://prove2.me/theorems/4e23474c-b181-5f18-8831-d42a5d56e7e2
-- title:
--   Val At: ord eq
-- statement:
--   The Val At construction uses the ord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceOverJLineOfUpperHalfPlanePoint.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceOverJLineOfUpperHalfPlanePoint.lean#L38-L40

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_88.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ValAt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ValAt.ord_eq (X : Tower Ω ε) {τ : ℂ} (hτ : τ ∈ Hs) {x : X.K} {φ : ℂ → ℂ} (h : X.an x = (φ : Mero)) :
    ord X τ x = meromorphicOrderAt φ τ := by sorry
