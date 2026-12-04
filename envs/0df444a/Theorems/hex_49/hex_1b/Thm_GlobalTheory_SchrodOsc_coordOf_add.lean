-- Prove2me | Theorems.hex_49.hex_1b.Thm_GlobalTheory_SchrodOsc_coordOf_add
-- name    : GlobalTheory.SchrodOsc.coordOf_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:01:57.939469+00:00
-- url     : https://prove2.me/theorems/491b566d-ff36-5e57-907c-9acd7db02fc0
-- title:
--   Schrod Osc: coord Of add
-- statement:
--   The Schrod Osc construction uses the coord Of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOscillatorActionNormalisingSchrodingerOper.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOscillatorActionNormalisingSchrodingerOper.lean#L165-L169

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_65.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOsc
import Definitions.hex_9a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionNormalisingSchrodingerOper
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil Matrix
noncomputable section
open GlobalTheory GlobalTheory.SchrodOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.SchrodOsc.coordOf_add (z z' : Fin (Fintype.card {n // sgn (ι := ι) (P := P) (Q := Q) (R := R) (S := S) n = true}) ⊕
    Fin (Fintype.card {n // ¬ sgn (ι := ι) (P := P) (Q := Q) (R := R) (S := S) n = true}) → ℂ) :
    coordOf (z + z') = coordOf z + coordOf z' := by sorry
