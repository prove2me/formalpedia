-- Prove2me | Theorems.hex_54.hex_61.Thm_GlobalTheory_CellDec_isOpen_intAway
-- name    : GlobalTheory.CellDec.isOpen_intAway
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:05.230343+00:00
-- url     : https://prove2.me/theorems/54611ed3-d5f9-5bbe-b732-92e465bbaaba
-- title:
--   Cell Dec: is Open int Away
-- statement:
--   The Cell Dec construction uses the is Open int Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsOpenAdelicUnipotentTimesIntegralOutsideSet.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsOpenAdelicUnipotentTimesIntegralOutsideSet.lean#L23-L31

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CellDec
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CellDec.isOpen_intAway (S : Finset (HeightOneSpectrum (𝓞 E))) :
    IsOpen {f : Af E | ∀ v, v ∉ S → f v ∈ v.adicCompletionIntegers E} := by sorry
