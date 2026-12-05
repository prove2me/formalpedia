-- Prove2me | Theorems.hex_8a.hex_d3.Thm_GlobalTheory_PtEx_isFrame_map
-- name    : GlobalTheory.PtEx.isFrame_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:22:53.475974+00:00
-- url     : https://prove2.me/theorems/8ad3eb2b-4e9a-5e88-bc3f-1f5f8abf63f2
-- title:
--   Pt Ex: is Frame map
-- statement:
--   The Pt Ex construction uses the is Frame map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L437-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L437-L443

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
open scoped ComplexOrder
variable {n r p : ℕ}
variable {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {T T' : E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {τ : E →+* ℂ}

theorem GlobalTheory.PtEx.isFrame_map (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) (hP : IsFrame σ J T P) :
    IsFrame (starRingEnd ℂ) (J.map τ) (τ T) (P.map τ) := by sorry
