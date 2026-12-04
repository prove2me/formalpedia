-- Prove2me | Theorems.hex_93.hex_b9.Thm_GlobalTheory_Katz_CobCob_constantCoeff_threeGroupsThirdVariables
-- name    : GlobalTheory.Katz.CobCob.constantCoeff_threeGroupsThirdVariables
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:40:24.814961+00:00
-- url     : https://prove2.me/theorems/93b9d702-9ea1-5417-b7a7-6afc4516a0bb
-- title:
--   Cob Cob: constant Coeff three Groups Third Variables
-- statement:
--   The Cob Cob construction uses the constant Coeff three Groups Third Variables property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryTwoCoboundaryOne.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryTwoCoboundaryOne.lean#L55-L58

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CobCob
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.CobCob.constantCoeff_threeGroupsThirdVariables (i : Fin d) :
    constantCoeff (_root_.GlobalTheory.Katz.x3 (R := R) i) = 0 := by sorry
