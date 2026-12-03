-- Prove2me | Theorems.hex_55.hex_a0.Thm_GlobalTheory_MeanDual_covol_invT_le
-- name    : GlobalTheory.MeanDual.covol_invT_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:04.028899+00:00
-- url     : https://prove2.me/theorems/55a0214d-8d98-5d56-ae17-9ef2904ee331
-- title:
--   Mean Dual: covol inv T le
-- statement:
--   The Mean Dual construction uses the covol inv T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L333-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L333-L345

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
variable {E j}
variable (E j)
variable {E j}

theorem GlobalTheory.MeanDual.covol_invT_le {Λ Λ' : Submodule (𝓞 E) (Fin j → E)} (h : trDual E j Λ' = Λ)
    (f f' : MatInf E j → ENNReal) (hf : ∀ x ∈ {g | 0 < detNorm E j g}, f x = f' (invT E j x))
    (hm : Measurable ({g | 0 < detNorm E j g}.indicator f')) :
    covol (autGL E j Λ) ((haarGL E j).withDensity f) {g | 0 < detNorm E j g} ≤
      covol (autGL E j Λ') ((haarGL E j).withDensity f') {g | 0 < detNorm E j g} := by sorry
