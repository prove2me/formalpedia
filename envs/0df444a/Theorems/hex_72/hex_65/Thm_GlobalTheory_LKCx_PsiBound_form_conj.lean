-- Prove2me | Theorems.hex_72.hex_65.Thm_GlobalTheory_LKCx_PsiBound_form_conj
-- name    : GlobalTheory.LKCx.PsiBound.form_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:08.723589+00:00
-- url     : https://prove2.me/theorems/72650b3a-6e3a-50c1-b3f1-e38e2aeff7fa
-- title:
--   Psi Bound: form conj
-- statement:
--   The Psi Bound construction uses the form conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairValueLinear.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairValueLinear.lean#L15-L17

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_46.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHaarMeasureScaling
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacter
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZero
import Definitions.hex_01.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLower
import Definitions.hex_5e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperplane
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairValueLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.PsiBound

theorem GlobalTheory.LKCx.PsiBound.form_conj {n : ℕ} (Z M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    star x ⬝ᵥ ((Zᴴ * M * Z) *ᵥ y) = star (Z *ᵥ x) ⬝ᵥ (M *ᵥ (Z *ᵥ y)) := by sorry
