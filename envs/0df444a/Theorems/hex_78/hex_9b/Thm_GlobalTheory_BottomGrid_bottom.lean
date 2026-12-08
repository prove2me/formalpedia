-- Prove2me | Theorems.hex_78.hex_9b.Thm_GlobalTheory_BottomGrid_bottom
-- name    : GlobalTheory.BottomGrid.bottom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:07:33.073476+00:00
-- url     : https://prove2.me/theorems/789b0f17-58e9-5d3b-9564-9c2dcc16f7b6
-- title:
--   Bottom Grid: bottom
-- statement:
--   The Bottom Grid construction uses the bottom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRowGridBottomSelfDualLattices.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRowGridBottomSelfDualLattices.lean#L16-L43

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_9c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceLevelOfEmbeddingStatement
import Definitions.hex_61.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryLatticeCongruenceMemConjugateIdealInfStatement
import Definitions.hex_bb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusInfConjLeSpanTypePrimesProductStatement
import Definitions.hex_ac.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardNegativeSignsDiagonalFrameEqSignatureStatement
import Definitions.hex_46.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRowGridBottomSelfDualLattices
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BottomGrid

theorem GlobalTheory.BottomGrid.bottom : All fun {D} _ {L} _ {G} _ _ => IsSelfDualC (Yc D 0) (L.ΛY 0) ∧ IsSelfDualC (G.V (.core 0)) (G.Λ (.core 0)) ∧ G.Λ (.core 0) = G.sp.dec0.lat (L.ΛY 0) (fun _ => 1) ∧ zv G.sp.dec0 ∈ G.Λ (.core 0) ∧ (∀ k ∈ GfC (Yc D 0), Lev.finE (G.V (.core 0)) (stabilizerEmbedding G.sp.dec0 k) ∈ G.levCong (.core 0) → k ∈ levRow L) ∧ (Yc D 0).rank = D.R.r ∧ (G.V (.core 0)).rank = D.R.r + 1 ∧ ∀ (A : Fr (Yc D 0)) τ, (Finset.univ.filter fun a => A.ε τ a = false).card ≤ D.R.m := by sorry
