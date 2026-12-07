-- Prove2me | Theorems.hex_83.hex_a0.Thm_GlobalTheory_T_finiteDimensional_kummerFieldOfPowerIdealRoots
-- name    : GlobalTheory.T.finiteDimensional_kummerFieldOfPowerIdealRoots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:08:27.942458+00:00
-- url     : https://prove2.me/theorems/83a0cabc-2857-5b59-beaf-ca8c11c94519
-- title:
--   T: finite Dimensional kummer Field Of Power Ideal Roots
-- statement:
--   The T construction uses the finite Dimensional kummer Field Of Power Ideal Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalKummerFieldOfPowerIdealRootsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalKummerFieldOfPowerIdealRootsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRoots
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_kummerFieldOfPowerIdealRoots : ∀ (E : Type) [Field E] [NumberField E] (φ : E →+* ℂ) (h : ℕ), h ≠ 0 → FiniteDimensional ℚ (kummerField φ h) := by sorry
