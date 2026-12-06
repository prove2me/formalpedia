-- Prove2me | Theorems.hex_cd.hex_af.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Eu_mul
-- name    : GlobalTheory.CompanionTheory.ModelS.Fhw.Eu_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:46.053493+00:00
-- url     : https://prove2.me/theorems/cdaf8a1f-3fef-505d-a1a1-df21abb54485
-- title:
--   Fhw: Eu mul
-- statement:
--   The Fhw construction uses the Eu mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionKHighestWeight.lean#L324-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionKHighestWeight.lean#L324-L330

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.Fhw.Eu_mul {P Q : Mat n → ℂ} {g : Mat n} (hP : DifferentiableAt ℝ P g) (hQ : DifferentiableAt ℝ Q g)
    (s : Bool) (a b : Fin n) :
    Eu s a b (fun x => P x * Q x) g = Eu s a b P g * Q g + P g * Eu s a b Q g := by sorry
