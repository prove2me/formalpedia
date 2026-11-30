-- Prove2me | Theorems.hex_7c.hex_2a.Thm_GlobalTheory_KZ_H3_UnRoot_eventually_of_germ_eq
-- name    : GlobalTheory.KZ.H3.UnRoot.eventually_of_germ_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:23:53.59299+00:00
-- url     : https://prove2.me/theorems/7c2ae1e5-3844-5e6c-8d5c-27f7b760b5f9
-- title:
--   Un Root: eventually of germ eq
-- statement:
--   The Un Root construction uses the eventually of germ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsRootOfMemUn.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsRootOfMemUn.lean#L19-L27

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerPlaceAtUpperHalfPlanePointStatement
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneStatement
import Definitions.hex_42.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsRootOfMemUn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.UnRoot

theorem GlobalTheory.KZ.H3.UnRoot.eventually_of_germ_eq {φ ψ : ℂ → ℂ} (h : (φ : Mero) = (ψ : Mero)) {τ : ℂ} (hτ : τ ∈ Hs) :
    ∀ᶠ z in 𝓝[≠] τ, φ z = ψ z := by sorry
