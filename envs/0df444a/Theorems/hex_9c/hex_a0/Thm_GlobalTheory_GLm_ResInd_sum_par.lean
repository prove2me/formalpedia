-- Prove2me | Theorems.hex_9c.hex_a0.Thm_GlobalTheory_GLm_ResInd_sum_par
-- name    : GlobalTheory.GLm.ResInd.sum_par
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:11:18.487598+00:00
-- url     : https://prove2.me/theorems/9ca0b372-6de0-5de4-9486-e25fd73386c0
-- title:
--   Res Ind: sum par
-- statement:
--   The Res Ind construction uses the sum par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L24-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L24-L71

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.ResInd.sum_par (a b n : ℕ) (hn : n = a + b) (Φ : Gn g a → Gn g b → ℂ) :
    (∑ x : Gn g n, if InPar a (x : Mt g n) then
      Φ (toG (tl a (x : Mt g n))) (toG (br a b (x : Mt g n))) else 0) =
      (g : ℂ) ^ (a * b) * ∑ h₁, ∑ h₂, Φ h₁ h₂ := by sorry
