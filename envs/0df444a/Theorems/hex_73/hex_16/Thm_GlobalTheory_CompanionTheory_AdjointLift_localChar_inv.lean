-- Prove2me | Theorems.hex_73.hex_16.Thm_GlobalTheory_CompanionTheory_AdjointLift_localChar_inv
-- name    : GlobalTheory.CompanionTheory.AdjointLift.localChar_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:57.940189+00:00
-- url     : https://prove2.me/theorems/7316a832-77bc-5b54-9468-b4c88b2db517
-- title:
--   Adjoint Lift: local Char inv
-- statement:
--   The Adjoint Lift construction uses the local Char inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleCharacterInv.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleCharacterInv.lean#L12-L15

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

theorem GlobalTheory.CompanionTheory.AdjointLift.localChar_inv (c : HeckeCharacter ℚ) (v : Pl) :
    localChar c⁻¹ v = (localChar c v)⁻¹ := by sorry
