-- Prove2me | Theorems.hex_58.hex_53.Thm_GlobalTheory_Mem_FieldsEx_capit_of_kummer
-- name    : GlobalTheory.Mem.FieldsEx.capit_of_kummer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:57:40.62683+00:00
-- url     : https://prove2.me/theorems/5853502a-92ac-5fb4-888e-90aa4157eadb
-- title:
--   Fields Ex: capit of kummer
-- statement:
--   The Fields Ex construction uses the capit of kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean#L87-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean#L87-L107

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E] {h : ℕ}

theorem GlobalTheory.Mem.FieldsEx.capit_of_kummer (φ : E →+* ℂ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hV : kummerField φ (classNumber E) ≤ K) (𝔞 : Ideal (𝓞 E)) : ∃ β : K,
      Submodule.span (𝓞 K) {β} = Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = φ (a : E)} := by sorry
