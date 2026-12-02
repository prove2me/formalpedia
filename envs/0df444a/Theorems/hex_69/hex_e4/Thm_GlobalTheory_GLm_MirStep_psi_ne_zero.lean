-- Prove2me | Theorems.hex_69.hex_e4.Thm_GlobalTheory_GLm_MirStep_psi_ne_zero
-- name    : GlobalTheory.GLm.MirStep.psi_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:37:44.109431+00:00
-- url     : https://prove2.me/theorems/69e44e5c-2655-4030-bb1e-f56abb30de58
-- title:
--   Mir Step: psi ne zero
-- statement:
--   The Mir Step construction uses the psi ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L212-L215

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem GlobalTheory.GLm.MirStep.psi_ne_zero (ψ : AddChar (ZMod g) ℂ) (a : ZMod g) : ψ a ≠ 0 := by sorry
