-- Prove2me | Theorems.hex_57.hex_56.Thm_GlobalTheory_HermitianMajorantIdentities_form_vecMulVec
-- name    : GlobalTheory.HermitianMajorantIdentities.form_vecMulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:33.479975+00:00
-- url     : https://prove2.me/theorems/575656c8-29b7-5e51-ab4d-b270fc7da74f
-- title:
--   Hermitian Majorant Identities: form vec Mul Vec
-- statement:
--   The Hermitian Majorant Identities construction uses the form vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefMajorantOfPositiveIndexOne.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefMajorantOfPositiveIndexOne.lean#L15-L17

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_cb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefMajorantOfPositiveIndexOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip
open GlobalTheory GlobalTheory.HermitianMajorantIdentities

theorem GlobalTheory.HermitianMajorantIdentities.form_vecMulVec {n : ℕ} (u x : Fin n → ℂ) :
    star x ⬝ᵥ vecMulVec u (star u) *ᵥ x = (star x ⬝ᵥ u) * (star u ⬝ᵥ x) := by sorry
