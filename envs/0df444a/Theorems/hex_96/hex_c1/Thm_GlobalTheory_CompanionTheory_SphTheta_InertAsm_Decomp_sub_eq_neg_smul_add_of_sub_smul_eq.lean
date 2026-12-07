-- Prove2me | Theorems.hex_96.hex_c1.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_Decomp_sub_eq_neg_smul_add_of_sub_smul_eq
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp.sub_eq_neg_smul_add_of_sub_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:15.081093+00:00
-- url     : https://prove2.me/theorems/96c13229-984a-5d9f-b8af-32919fd32f0e
-- title:
--   Decomp: sub eq neg smul add of sub smul eq
-- statement:
--   The Decomp construction uses the sub eq neg smul add of sub smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedExtensionWhittakerFormula.lean#L106-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedExtensionWhittakerFormula.lean#L106-L184

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_d3.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantSeparatingSubalgebraStatement
import Definitions.hex_4c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionWhittakerFormula
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)]
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (modulus_norm)

theorem GlobalTheory.CompanionTheory.SphTheta.InertAsm.Decomp.sub_eq_neg_smul_add_of_sub_smul_eq (χ : AddChar F Circle) (hχ : IsStd χ) (c : Eˣ →* ℂˣ) (hc : IsUnramifiedChar c)
    (Φ : E → ℂ) (hΦ : Φ ∈ GL2LocalData.SBc F E c) :
    ∃ (s : Eˣ) (n : ℕ) (a : Fin n → ℂ) (y : Fin n → F), ∀ x, Φ x =
      ∑ j, a j * ((χ (y j * Algebra.norm F x) : ℂ) * intInd (x * (s : E))) := by sorry
