-- Prove2me | Theorems.hex_bb.hex_6a.Thm_GlobalTheory_GLm_MirStep_sum_mir
-- name    : GlobalTheory.GLm.MirStep.sum_mir
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:18:16.164641+00:00
-- url     : https://prove2.me/theorems/bb6a9c03-94b3-4f35-ad6f-37a7854aec04
-- title:
--   Mir Step: sum mir
-- statement:
--   The Mir Step construction uses the sum mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L113-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L113-L129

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

theorem GlobalTheory.GLm.MirStep.sum_mir (Φ : Gn g (m + 1) → ℂ) (hΦ : ∀ y : Gn g (m + 1), ¬ InMir (y : Mt g (m + 1)) → Φ y = 0) :
    ∑ y, Φ y = ∑ h : Gn g m, ∑ v, Φ (E h v) := by sorry
