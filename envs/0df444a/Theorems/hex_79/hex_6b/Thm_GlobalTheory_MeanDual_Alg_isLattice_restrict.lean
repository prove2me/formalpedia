-- Prove2me | Theorems.hex_79.hex_6b.Thm_GlobalTheory_MeanDual_Alg_isLattice_restrict
-- name    : GlobalTheory.MeanDual.Alg.isLattice_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:10.857988+00:00
-- url     : https://prove2.me/theorems/796b0801-d1df-5f96-bb6a-e5cefca18c9e
-- title:
--   Alg: is Lattice restrict
-- statement:
--   The Alg construction uses the is Lattice restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsLatticeTraceDualAndTraceDualTraceDual.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsLatticeTraceDualAndTraceDualTraceDual.lean#L82-L94

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_d1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
noncomputable section
open GlobalTheory GlobalTheory.MeanDual GlobalTheory.MeanDual.Alg
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.MeanDual.Alg.isLattice_restrict (Λ : Submodule (𝓞 E) (Fin j → E)) (h : Submodule.IsLattice E Λ) :
    Submodule.IsLattice ℚ (Λ.restrictScalars ℤ) := by sorry
