-- Prove2me | Theorems.hex_63.hex_f2.Thm_GlobalTheory_GLm_MirStep_inMir_iff_row
-- name    : GlobalTheory.GLm.MirStep.inMir_iff_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:42:55.64746+00:00
-- url     : https://prove2.me/theorems/63f265ad-a411-5452-b24c-a8baf57718aa
-- title:
--   Mir Step: in Mir iff row
-- statement:
--   The Mir Step construction uses the in Mir iff row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L43-L57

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

theorem GlobalTheory.GLm.MirStep.inMir_iff_row {n : ℕ} (l : Fin n) (hl : (l : ℕ) + 1 = n) (M : Mt g n) :
    InMir M ↔ Pi.single l 1 ᵥ* M = Pi.single l 1 := by sorry
