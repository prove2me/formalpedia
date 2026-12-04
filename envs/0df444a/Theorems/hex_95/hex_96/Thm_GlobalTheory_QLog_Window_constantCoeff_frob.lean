-- Prove2me | Theorems.hex_95.hex_96.Thm_GlobalTheory_QLog_Window_constantCoeff_frob
-- name    : GlobalTheory.QLog.Window.constantCoeff_frob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:23.65149+00:00
-- url     : https://prove2.me/theorems/959691d3-baa0-5367-91b2-240202e7137b
-- title:
--   Window: constant Coeff frob
-- statement:
--   The Window construction uses the constant Coeff frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffFrob.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffFrob.lean#L104-L109

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Window
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] (p : ℕ) [hp : Fact p.Prime]
  {σ : Type} [Finite σ] (s : Q →+* Q)

theorem GlobalTheory.QLog.Window.constantCoeff_frob {f : MvPowerSeries σ Q} (hf : constantCoeff f = 0) :
    constantCoeff (frob p s f) = 0 := by sorry
