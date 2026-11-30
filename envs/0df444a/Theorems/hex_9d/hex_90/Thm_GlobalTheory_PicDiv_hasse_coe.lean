-- Prove2me | Theorems.hex_9d.hex_90.Thm_GlobalTheory_PicDiv_hasse_coe
-- name    : GlobalTheory.PicDiv.hasse_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:11.053603+00:00
-- url     : https://prove2.me/theorems/9d90d886-0c2c-4f8c-a361-6fa5d56b4805
-- title:
--   Pic Div: hasse coe
-- statement:
--   The Pic Div construction uses the hasse coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasseDerivativePowerSeriesMulSubstLeibniz.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasseDerivativePowerSeriesMulSubstLeibniz.lean#L10-L13

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_09.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]

theorem GlobalTheory.PicDiv.hasse_coe (l : ℕ) (f : R[X]) :
    hasse l (f : PowerSeries R) = ((hasseDeriv l f : R[X]) : PowerSeries R) := by sorry
