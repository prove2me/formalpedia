-- Prove2me | Theorems.hex_7d.hex_2d.Thm_P2M_GlobalTheory_FracBd_isIntegral_natCast__6425d271b764
-- name    : P2M_GlobalTheory_FracBd_isIntegral_natCast__6425d271b764
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:00.893734+00:00
-- url     : https://prove2.me/theorems/7d2d5c9f-05d6-5fab-98ae-618bdc0775f5
-- title:
--   P2 M Global Theory Frac Bd is Integral nat Cast  6425d271b764: P2 M Global Theory Frac Bd is Integral nat Cast  6425d271b764
-- statement:
--   The P2 M Global Theory Frac Bd is Integral nat Cast  6425d271b764 construction uses the P2 M Global Theory Frac Bd is Integral nat Cast  6425d271b764 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitJPolynomialBoundedDenominators.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitJPolynomialBoundedDenominators.lean#L22-L23

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem P2M_GlobalTheory_FracBd_isIntegral_natCast__6425d271b764 (n : ℕ) : IsIntegral ℤ (n : Ω) := by sorry

alias «GlobalTheory».«FracBd».«isIntegral_natCast'» := P2M_GlobalTheory_FracBd_isIntegral_natCast__6425d271b764
