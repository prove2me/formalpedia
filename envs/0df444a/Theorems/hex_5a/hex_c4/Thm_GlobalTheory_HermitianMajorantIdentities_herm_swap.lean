-- Prove2me | Theorems.hex_5a.hex_c4.Thm_GlobalTheory_HermitianMajorantIdentities_herm_swap
-- name    : GlobalTheory.HermitianMajorantIdentities.herm_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:31.903014+00:00
-- url     : https://prove2.me/theorems/5ac4f40e-2aba-5ed4-80fb-9e04aec49662
-- title:
--   Hermitian Majorant Identities: herm swap
-- statement:
--   The Hermitian Majorant Identities construction uses the herm swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefMajorantOfPositiveIndexOne.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefMajorantOfPositiveIndexOne.lean#L19-L21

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

theorem GlobalTheory.HermitianMajorantIdentities.herm_swap {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (x y : Fin n → ℂ) :
    star y ⬝ᵥ H *ᵥ x = star (star x ⬝ᵥ H *ᵥ y) := by sorry
