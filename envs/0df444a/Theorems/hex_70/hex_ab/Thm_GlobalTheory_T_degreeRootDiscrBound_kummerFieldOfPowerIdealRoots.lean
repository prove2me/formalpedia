-- Prove2me | Theorems.hex_70.hex_ab.Thm_GlobalTheory_T_degreeRootDiscrBound_kummerFieldOfPowerIdealRoots
-- name    : GlobalTheory.T.degreeRootDiscrBound_kummerFieldOfPowerIdealRoots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:19:28.164851+00:00
-- url     : https://prove2.me/theorems/70ab9094-6856-556e-bcad-9f31c43d4f56
-- title:
--   T: degree Root Discr Bound kummer Field Of Power Ideal Roots
-- statement:
--   The T construction uses the degree Root Discr Bound kummer Field Of Power Ideal Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegreeRootDiscrBoundKummerFieldOfPowerIdealRootsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegreeRootDiscrBoundKummerFieldOfPowerIdealRootsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRootsStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.degreeRootDiscrBound_kummerFieldOfPowerIdealRoots : ∀ (E : Type) [Field E] [NumberField E] (φ : E →+* ℂ) (h : ℕ), 0 < h → Sz (kummerField φ h) (Real.log (Module.finrank ℚ E) + ((NumberField.Units.rank E + 2) * Real.log h + Real.log (classNumber E))) (Real.log |((discr E : ℤ) : ℝ)| / Module.finrank ℚ E + ((NumberField.Units.rank E + 2) * Real.log h + Real.log (classNumber E))) := by sorry
