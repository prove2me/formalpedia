-- Prove2me | Theorems.hex_88.hex_ba.Thm_GlobalTheory_GLm_MirStep_mir_step
-- name    : GlobalTheory.GLm.MirStep.mir_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:49:07.511999+00:00
-- url     : https://prove2.me/theorems/88ba660f-b777-56da-9b20-0274dfe4f540
-- title:
--   Mir Step: mir step
-- statement:
--   The Mir Step construction uses the mir step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L405-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L405-L414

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

theorem GlobalTheory.GLm.MirStep.mir_step : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) , ψ ≠ 1 → ∀ (m : ℕ) (F : Gn g (m + 1) → ℂ),
    1 ≤ m → IsMirClass F → ∀ p : Gn g (m + 1), InMir (p : Mt g (m + 1)) →
      F p = indR ψ m (m + 1) (der ψ m F) p + indV ψ m (tail ψ m F) p := by sorry
