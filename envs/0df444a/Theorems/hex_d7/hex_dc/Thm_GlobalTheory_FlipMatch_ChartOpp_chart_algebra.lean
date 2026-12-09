-- Prove2me | Theorems.hex_d7.hex_dc.Thm_GlobalTheory_FlipMatch_ChartOpp_chart_algebra
-- name    : GlobalTheory.FlipMatch.ChartOpp.chart_algebra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:44:47.404478+00:00
-- url     : https://prove2.me/theorems/d7dc8419-f378-580a-9b60-626f0df2531e
-- title:
--   Chart Opp: chart algebra
-- statement:
--   The Chart Opp construction uses the chart algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedLagrangianOppositeLagrangianChart.lean#L28-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedLagrangianOppositeLagrangianChart.lean#L28-L69

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_3e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtWAtPlSelf
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesSplitIdempotentSum
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_10.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianActionColumnBase
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_d9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedLagrangianOppositeLagrangianChart
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.FlipMatch GlobalTheory.FlipMatch.ChartOpp
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (blk blk_mul blk_transpose blk_one blk_map)

theorem GlobalTheory.FlipMatch.ChartOpp.chart_algebra {K : Type} [Field K] {n p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d)
    (Bp : GL (Fin n) K) (C cc : GL (Fin d) K) (G₁ : Matrix (Fin n) (Fin n) K) (hG₁ : G₁.det ≠ 0)
    (β₁ : GL (Fin n) K) (βV : GL (Fin p) K) (βV₁ : GL (Fin q) K)
    (GV : Matrix (Fin p) (Fin p) K) (GV₁ : Matrix (Fin q) (Fin q) K) (ξ : K) (hξ : ξ ≠ 0)
    (hC : C.val * cc.val = blk e βV.val (-βV₁.val)) :
    ∃ g : GL (Fin n) K, ∀ U Ub : Matrix (Fin n) (Fin d) K,
      g.val * (-(Bp.valᵀ * (-G₁) * Ub * (ξ • blk e GV GV₁) * C.val)) * cc.val =
          (β₁⁻¹).val * Ub * blk e (GV * βV.val) (-(GV₁ * βV₁.val)) ∧
      ξ⁻¹ • ((invT g).val * ((Bp⁻¹).val * U * ((C⁻¹).val)ᵀ) * (invT cc).val) =
          β₁.valᵀ * G₁ᵀ * U * blk e ((βV⁻¹).val)ᵀ (-((βV₁⁻¹).val)ᵀ) := by sorry
