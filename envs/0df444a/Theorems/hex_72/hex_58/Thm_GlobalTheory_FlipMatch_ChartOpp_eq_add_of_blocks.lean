-- Prove2me | Theorems.hex_72.hex_58.Thm_GlobalTheory_FlipMatch_ChartOpp_eq_add_of_blocks
-- name    : GlobalTheory.FlipMatch.ChartOpp.eq_add_of_blocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:44:42.912411+00:00
-- url     : https://prove2.me/theorems/7258f633-193b-51e9-bea2-c385bfda8119
-- title:
--   Chart Opp: eq add of blocks
-- statement:
--   The Chart Opp construction uses the eq add of blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedLagrangianOppositeLagrangianChart.lean#L154-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedLagrangianOppositeLagrangianChart.lean#L154-L167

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
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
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
variable {K R C : Type} [Field K] {n p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (eA : Fin n ≃ R) (eC : Fin d ≃ C)

theorem GlobalTheory.FlipMatch.ChartOpp.eq_add_of_blocks (co : Matrix R C K) (x y : Matrix (Fin n) (Fin n) K) (Z U : Matrix (Fin n) (Fin d) K)
    (P P' : Matrix (Fin p) (Fin p) K) (Q Q' : Matrix (Fin q) (Fin q) K)
    (hZ : (Z.submatrix id fun k => e (.inl k)) = 0) (hU : (U.submatrix id fun k => e (.inr k)) = 0)
    (h₁ : ∀ a k, co (eA a) (eC (e (.inl k))) = (y * (U.submatrix id fun k => e (.inl k)) * P') a k)
    (h₂ : ∀ a k, co (eA a) (eC (e (.inr k))) = (x * (Z.submatrix id fun k => e (.inr k)) * Q) a k) :
    co = reindex eA eC (x * Z * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.blk e P Q) + reindex eA eC (y * U * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.blk e P' Q') := by sorry
