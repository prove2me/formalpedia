-- Prove2me | Theorems.hex_5b.hex_da.Thm_GlobalTheory_PicDiv_constantCoeff_hasse
-- name    : GlobalTheory.PicDiv.constantCoeff_hasse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:11.577245+00:00
-- url     : https://prove2.me/theorems/5bda9694-5daf-4c56-9857-b3ef16412fe0
-- title:
--   Pic Div: constant Coeff hasse
-- statement:
--   The Pic Div construction uses the constant Coeff hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean#L16-L18

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]

theorem GlobalTheory.PicDiv.constantCoeff_hasse (l : ℕ) (φ : PowerSeries R) :
    PowerSeries.constantCoeff (hasse l φ) = PowerSeries.coeff l φ := by sorry
