-- Prove2me | Theorems.hex_5e.hex_87.Thm_GlobalTheory_DefiniteEnd_smooth_coefFun
-- name    : GlobalTheory.DefiniteEnd.smooth_coefFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:40.17089+00:00
-- url     : https://prove2.me/theorems/5e874faa-a7de-50de-aa7e-fd9065bb0ede
-- title:
--   Definite End: smooth coef Fun
-- statement:
--   The Definite End construction uses the smooth coef Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteDimensionalModel.lean#L313-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteDimensionalModel.lean#L313-L328

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
open NumberField Matrix
open scoped TensorProduct ContDiff Topology ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteEnd
variable {D : D7}
variable {V : HSp D} (c : CoefA V) {θ : InfFam D}
variable {c}
variable {F : GA D V → c.W}

theorem GlobalTheory.DefiniteEnd.smooth_coefFun (hθ : IsInfFam θ) (hc : c.Is) (hF : ∀ g, ∀ k ∈ GinfC V, F (g * k) = F g)
    (ℓ : c.W →L[ℂ] ℂ) (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (hX : ∀ i, Xs i ∈ lieAt V (τs i)) (g : GA D V) :
    ContDiff ℝ ∞ fun t : Fin k → ℝ => coefFun c F ℓ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod) := by sorry
