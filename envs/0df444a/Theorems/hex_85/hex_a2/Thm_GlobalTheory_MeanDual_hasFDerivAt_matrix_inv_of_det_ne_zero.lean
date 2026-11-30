-- Prove2me | Theorems.hex_85.hex_a2.Thm_GlobalTheory_MeanDual_hasFDerivAt_matrix_inv_of_det_ne_zero
-- name    : GlobalTheory.MeanDual.hasFDerivAt_matrix_inv_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:07.404791+00:00
-- url     : https://prove2.me/theorems/85a2b1e7-85f0-5c39-9832-bb00766988e9
-- title:
--   Mean Dual: has FDeriv At matrix inv of det ne zero
-- statement:
--   The Mean Dual construction uses the has FDeriv At matrix inv of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L51-L59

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
open scoped Matrix.Norms.Operator

theorem GlobalTheory.MeanDual.hasFDerivAt_matrix_inv_of_det_ne_zero {j : ℕ} (A : Matrix (Fin j) (Fin j) ℂ) (hA : A.det ≠ 0) :
    ∃ L : Matrix (Fin j) (Fin j) ℂ →L[ℝ] Matrix (Fin j) (Fin j) ℂ, (∀ h, L h = -A⁻¹ * h * A⁻¹) ∧
      HasFDerivAt (fun x : Matrix (Fin j) (Fin j) ℂ => x⁻¹) L A := by sorry
