-- Prove2me | Theorems.hex_5b.hex_a2.Thm_GlobalTheory_TriStep_tri
-- name    : GlobalTheory.TriStep.tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:11.932776+00:00
-- url     : https://prove2.me/theorems/5ba2a891-f01a-5804-bb5a-b19a18ea9739
-- title:
--   Tri Step: tri
-- statement:
--   The Tri Step construction uses the tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDoubleStepTrilinearFormProperties.lean#L88-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDoubleStepTrilinearFormProperties.lean#L88-L142

import Mathlib
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemTranslate
import Definitions.hex_00.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapBesselToFourierJacobiLocalModelStatement
import Definitions.hex_a1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapFourierJacobiToBesselLocalModelStatement
import Definitions.hex_f2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineContractionSplitPlaceLocalModelStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumLocalModelFormulaStatement
import Definitions.hex_23.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlacesStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergInvariantFactorsContraction
import Definitions.hex_6f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceColMem
import Definitions.hex_cd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftValueBilinearStatement
import Definitions.hex_e3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpaceOfTypedAutomorphicStatement
import Definitions.hex_5f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftValueEquivariantSymmetricUnipotentStatement
import Definitions.hex_54.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalBimodelTranslationStatement
import Definitions.hex_5c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftValueInvariantMiddleGLStatement
import Definitions.hex_c5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepValueEqTrilinearTensorValueStatement
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AconvSingleList
import Definitions.hex_22.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaTwoVarCombinationStatement
import Definitions.hex_de.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmoothStatement
import Definitions.hex_13.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTopStatement
import Definitions.hex_06.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontriviaStatement
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_a1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepTrilinearFormProperties
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx3_tri
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_BesselChar_StrictUp_tri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TriStep

theorem GlobalTheory.TriStep.tri : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (σ : ℕ) (S : Dbl2 ψ σ) (Q : QStep S) c₁ c₂, Q.Away c₁ → Q.Away c₂ → ∀ T₁ T₂, (ofSplit Q.q).IsModel ψ Q.F.G₀ Q.F.G₁ T₁ → (ofSplit Q.q).IsModel ψ Q.F.G₁ Q.F.G₂ T₂ → ∀ φ, IsContAut S.B.A φ → ∃ (A : Submodule ℂ (GA D S.B'.V → ℂ)) (τ : Representation ℂ (GL (Q.n₂ ⊕ Fin (Q.c + 1)) Q.k) A) (T : SB (Matrix Q.n₁ Q.n₀ Q.k) →ₗ[ℂ] SB (Matrix Q.n₂ Q.n₁ Q.k) →ₗ[ℂ] A →ₗ[ℂ] ℂ), IsSmoothRep τ ∧ (∀ y (f : A), (τ y f).1 = rTrans (Q.gl₂ y) f.1) ∧ (∀ f, IsContAut S.B'.V f → Q.Typed f → f ∈ A) ∧ TriPos Q.ψk Q.μ₁ Q.μ₂ (σ + 1) τ T ∧ (∀ Φ₁ Φ₂ (f : A), HasTensorVal (fun Ψ Φ₀ => app (T Ψ) (opEFJ Q.ψk Q.ν (σ + 1) Φ₀.1 Φ₂.1) f) (fl Q.ψk Q.ν Q.μ₁ (σ + 1) Φ₁.1) (S.val c₁ c₂ (T₁ Φ₁) (T₂ Φ₂) φ f.1 1 1 1)) ∧ ∀ (Ξ₁ : SB (Matrix Q.n₁ Q.n₀ Q.k)) (Ξ₂ : SB (Matrix Q.n₂ Q.n₁ Q.k)) d₁ d₂, (ofSplit Q.q).IsCombAt ψ Q.F.F₀ Q.F.F₁ d₁ Ξ₁.1 → (ofSplit Q.q).IsCombAt ψ Q.F.F₁ Q.F.F₂ d₂ Ξ₂.1 → ∀ O₁ O₂, IsOne O₁ → IsOne O₂ → ∀ f : A, T Ξ₁ Ξ₂ f = S.val (aconv [c₁, d₁]) (aconv [c₂, d₂]) (T₁ O₁) (T₂ O₂) φ f.1 1 1 1 := by sorry
