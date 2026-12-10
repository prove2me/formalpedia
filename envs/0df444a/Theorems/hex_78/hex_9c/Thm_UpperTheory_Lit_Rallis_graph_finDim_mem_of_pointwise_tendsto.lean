-- Prove2me | Theorems.hex_78.hex_9c.Thm_UpperTheory_Lit_Rallis_graph_finDim_mem_of_pointwise_tendsto
-- name    : UpperTheory.Lit.Rallis.graph_finDim_mem_of_pointwise_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:35:24.24727+00:00
-- url     : https://prove2.me/theorems/789cf276-e0d5-5595-9a66-f911df5defb7
-- title:
--   Rallis: graph fin Dim mem of pointwise tendsto
-- statement:
--   The Rallis construction uses the graph fin Dim mem of pointwise tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L26-L51

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis
open GlobalTheory

theorem UpperTheory.Lit.Rallis.graph_finDim_mem_of_pointwise_tendsto : ∀ (X : Type) (R : Submodule ℂ ((X → ℂ) × (X → ℂ))), (∀ E, (0, E) ∈ R → E = 0) → ∀ X₀ : Submodule ℂ (X → ℂ), FiniteDimensional ℂ X₀ → ∀ (a b : ℕ → X → ℂ) (a' b' : X → ℂ), (∀ j, a j ∈ X₀ ∧ (a j, b j) ∈ R) → (∀ x, Filter.Tendsto (fun j => a j x) Filter.atTop (nhds (a' x))) → (∀ x, Filter.Tendsto (fun j => b j x) Filter.atTop (nhds (b' x))) → (a', b') ∈ R := by sorry
