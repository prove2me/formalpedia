-- Prove2me | Theorems.hex_c9.hex_75.Thm_GlobalTheory_CompanionTheory_RSUnfold_lintegral_part
-- name    : GlobalTheory.CompanionTheory.RSUnfold.lintegral_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:41.932389+00:00
-- url     : https://prove2.me/theorems/c9751a2e-9529-553a-9654-db9f5ac521d9
-- title:
--   RSUnfold: lintegral part
-- statement:
--   The RSUnfold construction uses the lintegral part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L232-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L232-L248

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.lintegral_part {X ι : Type*} [MeasurableSpace X] [Countable ι] (m : Measure X) {S : Set X}
    (hS : MeasurableSet S) (T : ι → X ≃ᵐ X) (hT : ∀ i, MeasurePreserving (T i) m m)
    (hu : ∀ x, ∃! i, T i x ∈ S) (K : X → ℝ≥0∞) :
    ∫⁻ x, K x ∂m = ∑' i, ∫⁻ y in S, K ((T i).symm y) ∂m := by sorry
