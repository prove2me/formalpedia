-- Prove2me | Theorems.hex_cb.hex_9b.Thm_GlobalTheory_T_discriminant_different_product_formula
-- name    : GlobalTheory.T.discriminant_different_product_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:39.467922+00:00
-- url     : https://prove2.me/theorems/cb9be637-8a7b-537d-95f9-dc9397850b60
-- title:
--   T: discriminant different product formula
-- statement:
--   The T construction uses the discriminant different product formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/DiscriminantDifferentProductFormulaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/DiscriminantDifferentProductFormulaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_28.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DiscriminantDifferentProductFormula
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b1.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DiscriminantDifferentProductFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.discriminant_different_product_formula : ∀ (F : Type) [Field F] [NumberField F], (∀ᶠ v in Filter.cofinite, (Ideal.absNorm (v : HeightOneSpectrum (𝓞 F)).asIdeal : ℝ≥0) ^ (((-GroundTheory.Global.differentExp v : ℤ) : ℝ) / 2) = 1) ∧ Real.toNNReal (Real.sqrt |(discr F : ℝ)|) * ∏ᶠ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ≥0) ^ (((-GroundTheory.Global.differentExp v : ℤ) : ℝ) / 2) = 1 := by sorry
