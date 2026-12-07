-- Prove2me | Theorems.hex_c2.hex_4f.Thm_GlobalTheory_CoefInteg_core
-- name    : GlobalTheory.CoefInteg.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:54.873237+00:00
-- url     : https://prove2.me/theorems/c24fcf25-8f60-5b0e-887e-167f1786a985
-- title:
--   Coef Integ: core
-- statement:
--   The Coef Integ construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableMatrixCoeffAdelicIsotropicPart.lean#L321-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableMatrixCoeffAdelicIsotropicPart.lean#L321-L500

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyWeilMatrixCoeffFinitePointInvariant
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_4e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffAdelicIsotropicPart
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_TwFour_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefInteg
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open GlobalTheory.Ker (ipO)
set_option synthInstance.maxHeartbeats 100000

theorem GlobalTheory.CoefInteg.core (D : D7) (V W S : HSp D) (hS : S.gram = 1) (C C' : Matrix (Fin V.rank) (Fin S.rank) D.host.E)
    (h1 : adj D C * V.gram * C' = 1) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (μ : Measure (Mx D W.rank S.rank)) (hμ : μ.IsAddHaarMeasure) (μV : Measure (WO V W)) (𝓕V : Set (WO V W))
    (hμV : μV.IsAddHaarMeasure) (h𝓕V : IsAddFundamentalDomain (ratL W V) 𝓕V μV) (F G : WO V W → ℂ)
    (hF : IsThetaFunO ψ V W F) (hG : IsThetaFunO ψ V W G) :
    Integrable (fun y : Mx D W.rank S.rank => ∫ w in 𝓕V, heisO ψ V W (isoPart V W C y) F w * star (G w) ∂μV) μ := by sorry
