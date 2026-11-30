-- Prove2me | Theorems.hex_a9.hex_5a.Thm_GlobalTheory_DecFrobPow_exists_field_cong_pow
-- name    : GlobalTheory.DecFrobPow.exists_field_cong_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:55:00.728777+00:00
-- url     : https://prove2.me/theorems/a95afff2-1911-5062-8754-29a0f5adce2d
-- title:
--   Dec Frob Pow: exists field cong pow
-- statement:
--   The Dec Frob Pow construction uses the exists field cong pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L97-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L97-L159

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_ed.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowCharPowEqSelf
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
noncomputable section
open GlobalTheory GlobalTheory.DecFrobPow

theorem GlobalTheory.DecFrobPow.exists_field_cong_pow : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (_h : IsPlaceOver A w),
    ∀ d ∈ Dec (F := E) A, ∀ y : Ω, ∃ K : IntermediateField E Ω, FiniteDimensional E K ∧ y ∈ K ∧
      ∃ j : ℕ, ∀ z ∈ K, A.valuation z ≤ 1 → A.valuation (d z - z ^ (normV w ^ j)) < 1 := by sorry
