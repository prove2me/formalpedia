-- Prove2me | Theorems.hex_52.hex_9e.Thm_GlobalTheory_HCF_norm_le_of_band_wide
-- name    : GlobalTheory.HCF.norm_le_of_band_wide
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:17:34.377724+00:00
-- url     : https://prove2.me/theorems/529eba70-5d9c-598c-a940-9f3e78ce6203
-- title:
--   HCF: norm le of band wide
-- statement:
--   The HCF construction uses the norm le of band wide property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeSupWiderBandGenCentralEigenforms.lean#L64-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeSupWiderBandGenCentralEigenforms.lean#L64-L113

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialSolutionSpaceFiniteDimensioStatement
import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIooStatement
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimContinuousNormLeOnIccOfDeterminedStatement
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurveStatement
import Definitions.hex_7b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSpanKilledScalarDerivaStatement
import Definitions.hex_34.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenforms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCF.norm_le_of_band_wide : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ (N : ℕ) (c : ℝ), 1 ≤ c → ∃ C : ℝ, ∀ φ ∈ Submodule.span ℂ (formsGL E a L W X N), ∀ M : ℝ, (∀ h ∈ band E a, ‖φ.1 h‖ ≤ M) → ∀ g : GA E a, c⁻¹ ≤ absDetA g → absDetA g ≤ 2 * c → ‖φ.1 g‖ ≤ C * M := by sorry
