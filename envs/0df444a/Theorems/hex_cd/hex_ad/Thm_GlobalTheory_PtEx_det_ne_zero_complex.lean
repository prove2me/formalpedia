-- Prove2me | Theorems.hex_cd.hex_ad.Thm_GlobalTheory_PtEx_det_ne_zero_complex
-- name    : GlobalTheory.PtEx.det_ne_zero_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:21:22.369287+00:00
-- url     : https://prove2.me/theorems/cdad04a0-820f-5010-b451-e16df541705b
-- title:
--   Pt Ex: det ne zero complex
-- statement:
--   The Pt Ex construction uses the det ne zero complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L369-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L369-L425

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

theorem GlobalTheory.PtEx.det_ne_zero_complex {J : Matrix (Fin n) (Fin n) ℂ} (hJ : cT (starRingEnd ℂ) J = J)
    (hs : Formalism.UG.HasSignature J p (r + 1)) {T T' : ℂ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    {P P' : Matrix (Fin n) (Fin (r + 1)) ℂ} (hP : IsFrame (starRingEnd ℂ) J T P)
    (hP' : IsFrame (starRingEnd ℂ) J T' P')
    (hG : Gq (starRingEnd ℂ) T T' (pairM (starRingEnd ℂ) J P' P) ≠ 0) :
    (pairM (starRingEnd ℂ) J P' P).det ≠ 0 := by sorry
