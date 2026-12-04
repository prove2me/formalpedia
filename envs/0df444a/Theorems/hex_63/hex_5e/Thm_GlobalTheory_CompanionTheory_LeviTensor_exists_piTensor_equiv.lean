-- Prove2me | Theorems.hex_63.hex_5e.Thm_GlobalTheory_CompanionTheory_LeviTensor_exists_piTensor_equiv
-- name    : GlobalTheory.CompanionTheory.LeviTensor.exists_piTensor_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:53.04711+00:00
-- url     : https://prove2.me/theorems/635e6e30-1681-5053-aa06-32b6b14a6f57
-- title:
--   Levi Tensor: exists pi Tensor equiv
-- statement:
--   The Levi Tensor construction uses the exists pi Tensor equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIrreducibleTensorDecomposition.lean#L351-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIrreducibleTensorDecomposition.lean#L351-L382

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
import Definitions.hex_67.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrreducibleOfFixed
import Definitions.hex_bd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfSumApplyEqZero
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviTensor
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LeviTensor.exists_piTensor_equiv : ∀ (s : ℕ) (Γ : Fin s → Type) [∀ a, Group (Γ a)] [∀ a, TopologicalSpace (Γ a)]
    [∀ a, IsTopologicalGroup (Γ a)], (∀ a, HasCOBasis (Γ a)) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (∀ a, Γ a) V), IsAdmissible ρ →
    ρ.IsIrreducible → ∃ σ : ∀ a, IrrRep (Γ a), Nonempty ((piTensor fun a => (σ a).ρ).Equiv ρ) := by sorry
