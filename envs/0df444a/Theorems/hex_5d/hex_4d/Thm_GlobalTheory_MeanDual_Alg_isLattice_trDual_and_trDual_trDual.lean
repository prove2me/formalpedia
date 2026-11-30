-- Prove2me | Theorems.hex_5d.hex_4d.Thm_GlobalTheory_MeanDual_Alg_isLattice_trDual_and_trDual_trDual
-- name    : GlobalTheory.MeanDual.Alg.isLattice_trDual_and_trDual_trDual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:07.503746+00:00
-- url     : https://prove2.me/theorems/5d4deef0-a526-5a6d-890c-2294f578aed6
-- title:
--   Alg: is Lattice tr Dual and tr Dual tr Dual
-- statement:
--   The Alg construction uses the is Lattice tr Dual and tr Dual tr Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsLatticeTraceDualAndTraceDualTraceDual.lean#L108-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsLatticeTraceDualAndTraceDualTraceDual.lean#L108-L137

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

theorem GlobalTheory.MeanDual.Alg.isLattice_trDual_and_trDual_trDual :
    ∀ (E : Type) [Field E] [NumberField E] (j : ℕ) (Λ : Submodule (𝓞 E) (Fin j → E)),
      Submodule.IsLattice E Λ →
        Submodule.IsLattice E (trDual E j Λ) ∧ trDual E j (trDual E j Λ) = Λ := by sorry
