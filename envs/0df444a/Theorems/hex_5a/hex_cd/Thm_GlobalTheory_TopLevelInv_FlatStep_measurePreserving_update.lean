-- Prove2me | Theorems.hex_5a.hex_cd.Thm_GlobalTheory_TopLevelInv_FlatStep_measurePreserving_update
-- name    : GlobalTheory.TopLevelInv.FlatStep.measurePreserving_update
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:29.377497+00:00
-- url     : https://prove2.me/theorems/5acdddd6-368d-5ece-b662-e87728e74905
-- title:
--   Flat Step: measure Preserving update
-- statement:
--   The Flat Step construction uses the measure Preserving update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatTensorMoveArgumentsLastRowVertex.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatTensorMoveArgumentsLastRowVertex.lean#L64-L73

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnfSupportOfNeOne
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepLeftChangeMeasurePreservingStatement
import Definitions.hex_a4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowVertexAdjacentStepsTranslateFramesStatement
import Definitions.hex_40.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingFilledArgsMoveInnerLastColumnVertexStatement
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseAdjacentInnerStepsInvariantStatement
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DownwardVertexMapLastVertexMulOfFrameStatement
import Definitions.hex_18.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseLastInnerVertexInvariantStatement
import Definitions.hex_16.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorMoveArgumentsLastRowVertex
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.TopLevelInv GlobalTheory.TopLevelInv.FlatStep
open GlobalTheory.FunObj.FiniteSupport
variable {k : Type} [Field k]
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.TopLevelInv.FlatStep.measurePreserving_update {Γ : Grid k} (ν : Measure k) (Ψ : StepFam Γ)
    (hΨ : ∀ i, MeasurePreserving (Ψ i) (stepVol ν _ _ _) (stepVol ν _ _ _)) (i₀ : Fin (Γ.m - 1))
    (φ : (StepVar (Fin (topRank Γ (i₀ + 1))) (Γ.m - 2 - i₀) (Fin (topRank Γ i₀)) → k) ≃ᵐ
      (StepVar (Fin (topRank Γ (i₀ + 1))) (Γ.m - 2 - i₀) (Fin (topRank Γ i₀)) → k))
    (hφ : MeasurePreserving φ (stepVol ν _ _ _) (stepVol ν _ _ _)) :
    ∀ i, MeasurePreserving ((Function.update Ψ i₀ φ : StepFam Γ) i) (stepVol ν _ _ _) (stepVol ν _ _ _) := by sorry
