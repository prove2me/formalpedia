-- Prove2me | Theorems.hex_4c.hex_1c.Thm_GlobalTheory_MeanDual_LatticeDual_exists_trDual
-- name    : GlobalTheory.MeanDual.LatticeDual.exists_trDual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:09.974576+00:00
-- url     : https://prove2.me/theorems/4c1c7ada-e8ce-59fa-8d17-fe86291ec64a
-- title:
--   Lattice Dual: exists tr Dual
-- statement:
--   The Lattice Dual construction uses the exists tr Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean#L97-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean#L97-L167

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeSmulMem
import Definitions.hex_96.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual GlobalTheory.MeanDual.LatticeDual
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.MeanDual.LatticeDual.exists_trDual (hE : IsTotallyComplex E) {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E))
    (hΛ : Submodule.IsLattice E Λ) (u : InfinitePlace E → Fin j → ℂ)
    (hu : ∀ x ∈ Λ, ∃ z : ℤ, ∑ w : InfinitePlace E, ((fun a => w.embedding (x a)) ⬝ᵥ u w).re = z) :
    ∃ y ∈ trDual E j Λ, ∀ w a, u w a = w.embedding (y a) := by sorry
