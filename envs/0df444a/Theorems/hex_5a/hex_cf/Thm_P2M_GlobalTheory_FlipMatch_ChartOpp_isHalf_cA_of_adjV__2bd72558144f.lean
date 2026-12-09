-- Prove2me | Theorems.hex_5a.hex_cf.Thm_P2M_GlobalTheory_FlipMatch_ChartOpp_isHalf_cA_of_adjV__2bd72558144f
-- name    : P2M_GlobalTheory_FlipMatch_ChartOpp_isHalf_cA_of_adjV__2bd72558144f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:01:10.131647+00:00
-- url     : https://prove2.me/theorems/5acf4c8d-5ca3-5b5f-abc0-70300eb12364
-- title:
--   P2 M Global Theory Flip Match Chart Opp is Half c A of adj V  2bd72558144f: P2 M Global Theory Flip Match Chart Opp is Half c A of adj V  2bd72558144f
-- statement:
--   The P2 M Global Theory Flip Match Chart Opp is Half c A of adj V  2bd72558144f construction uses the P2 M Global Theory Flip Match Chart Opp is Half c A of adj V  2bd72558144f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedLagrangianOppositeLagrangianChart.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedLagrangianOppositeLagrangianChart.lean#L97-L108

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
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
variable {D : D7}

theorem P2M_GlobalTheory_FlipMatch_ChartOpp_isHalf_cA_of_adjV__2bd72558144f {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ} (e : Num G i j)
    {m : ℕ} {b : AE D} {u : Matrix (Fin m) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)}
    (h : IsHalf b (adjV₁ e u)) : IsHalf (cA D b) (u.submatrix id fun k => e (.inr k)) := by sorry

alias «GlobalTheory».«FlipMatch».«ChartOpp».«isHalf_cA_of_adjV₁» := P2M_GlobalTheory_FlipMatch_ChartOpp_isHalf_cA_of_adjV__2bd72558144f
