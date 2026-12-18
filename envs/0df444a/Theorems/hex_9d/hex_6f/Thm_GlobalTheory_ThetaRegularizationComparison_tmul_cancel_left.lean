-- Prove2me | Theorems.hex_9d.hex_6f.Thm_GlobalTheory_ThetaRegularizationComparison_tmul_cancel_left
-- name    : GlobalTheory.ThetaRegularizationComparison.tmul_cancel_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:11:16.909723+00:00
-- url     : https://prove2.me/theorems/9d6f5e29-8401-54b2-94ca-0d599756d45b
-- title:
--   Theta Regularization Comparison: tmul cancel left
-- statement:
--   The Theta Regularization Comparison construction uses the tmul cancel left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageFactorNonvanishingScalars.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageFactorNonvanishingScalars.lean#L68-L72

import Mathlib
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSmul
import Definitions.hex_50.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFramesDoublingPolynomialExistsStatement
import Definitions.hex_90.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopGridStagePolynomialExists
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTowerStageFiniteFactorStatement
import Definitions.hex_70.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatchedFlipThetaIntegral
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialRouteSubmodule
import Definitions.hex_17.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalMatchingOfHoweDualityStatement
import Definitions.hex_56.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralsOfMinguezStatement
import Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageFactorNonvanishingScalars
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaRegularizationComparison

theorem GlobalTheory.ThetaRegularizationComparison.tmul_cancel_left {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] {x : P} (hx : x ≠ 0) {u u' : Q}
    (h : x ⊗ₜ[ℂ] u = x ⊗ₜ[ℂ] u') : u = u' := by sorry
