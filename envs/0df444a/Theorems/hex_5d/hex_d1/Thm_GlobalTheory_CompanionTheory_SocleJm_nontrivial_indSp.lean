-- Prove2me | Theorems.hex_5d.hex_d1.Thm_GlobalTheory_CompanionTheory_SocleJm_nontrivial_indSp
-- name    : GlobalTheory.CompanionTheory.SocleJm.nontrivial_indSp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:30:09.07217+00:00
-- url     : https://prove2.me/theorems/5dd10446-5567-5b71-afc7-5bca60e0437e
-- title:
--   Socle Jm: nontrivial ind Sp
-- statement:
--   The Socle Jm construction uses the nontrivial ind Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SocleOfMultiplicityOne.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SocleOfMultiplicityOne.lean#L155-L160

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetWordMultiplicityAdditiveJordanHolder
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationTprodChevalley
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SocleJm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] {V W U X : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.CompanionTheory.SocleJm.nontrivial_indSp (e : (Σ a, m a) ≃ n) {ρ : Representation ℂ (Levi k m) X}
    (hρ : ρ.IsIrreducible) (hsρ : IsSmooth ρ) : Nontrivial (IndSp e ρ) := by sorry
