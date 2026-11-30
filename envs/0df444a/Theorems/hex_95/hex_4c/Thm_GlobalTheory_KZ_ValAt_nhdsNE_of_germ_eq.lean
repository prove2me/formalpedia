-- Prove2me | Theorems.hex_95.hex_4c.Thm_GlobalTheory_KZ_ValAt_nhdsNE_of_germ_eq
-- name    : GlobalTheory.KZ.ValAt.nhdsNE_of_germ_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:06.326286+00:00
-- url     : https://prove2.me/theorems/954c5847-7fb9-4139-b148-074a7a12890f
-- title:
--   Val At: nhds NE of germ eq
-- statement:
--   The Val At construction uses the nhds NE of germ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceOverJLineOfUpperHalfPlanePoint.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceOverJLineOfUpperHalfPlanePoint.lean#L12-L20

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

theorem GlobalTheory.KZ.ValAt.nhdsNE_of_germ_eq {τ : ℂ} (hτ : τ ∈ Hs) {φ ψ : ℂ → ℂ} (h : (φ : Mero) = (ψ : Mero)) :
    φ =ᶠ[𝓝[≠] τ] ψ := by sorry
