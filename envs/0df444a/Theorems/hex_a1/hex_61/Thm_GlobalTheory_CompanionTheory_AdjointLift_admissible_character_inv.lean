-- Prove2me | Theorems.hex_a1.hex_61.Thm_GlobalTheory_CompanionTheory_AdjointLift_admissible_character_inv
-- name    : GlobalTheory.CompanionTheory.AdjointLift.admissible_character_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:55.582439+00:00
-- url     : https://prove2.me/theorems/a1613430-16ae-5ca5-91fd-6ffb0c1194fe
-- title:
--   Adjoint Lift: admissible character inv
-- statement:
--   The Adjoint Lift construction uses the admissible character inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleCharacterInv.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleCharacterInv.lean#L17-L28

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_9b.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCharacterInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S
open GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjointLift

theorem GlobalTheory.CompanionTheory.AdjointLift.admissible_character_inv {D : Dat} {c : HeckeCharacter ℚ} {δ : Bool} {S : Finset Pl} (h : admitted D c δ S) :
    admitted D c⁻¹ δ S := by sorry
