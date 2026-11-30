-- Prove2me | Theorems.hex_c6.hex_bd.Thm_GlobalTheory_Tw_PhiConjugateTranspose_phi_inv
-- name    : GlobalTheory.Tw.PhiConjugateTranspose.phi_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T21:13:43.953863+00:00
-- url     : https://prove2.me/theorems/c6bd3750-00b4-438c-bb16-ab849b564f28
-- title:
--   Phi Conjugate Transpose: phi inv
-- statement:
--   The Phi Conjugate Transpose construction uses the phi inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryTwistInvolutionGLProperties.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryTwistInvolutionGLProperties.lean#L44-L44

import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_85.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryTwistInvolutionGLProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Tw Matrix
open GlobalTheory GlobalTheory.Tw GlobalTheory.Tw.PhiConjugateTranspose
variable {n : ℕ} {R : Type} [CommRing R]

theorem GlobalTheory.Tw.PhiConjugateTranspose.phi_inv : (Phi n R)⁻¹ = (Phi n R)ᵀ := by sorry
