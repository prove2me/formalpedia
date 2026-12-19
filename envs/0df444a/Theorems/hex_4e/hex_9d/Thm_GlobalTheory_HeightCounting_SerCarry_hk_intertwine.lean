-- Prove2me | Theorems.hex_4e.hex_9d.Thm_GlobalTheory_HeightCounting_SerCarry_hk_intertwine
-- name    : GlobalTheory.HeightCounting.SerCarry.hk_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:16:21.020676+00:00
-- url     : https://prove2.me/theorems/4e9d18ff-8dfc-549e-b305-8a6e13ef0372
-- title:
--   Ser Carry: hk intertwine
-- statement:
--   The Ser Carry construction uses the hk intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReadingInjective.lean#L105-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReadingInjective.lean#L105-L121

import Mathlib
import Definitions.hex_ff.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeSameMap
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsIsHeckeSetting
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_eb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepSplittingCharactersTameLevelResidue
import Definitions.hex_03.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadingInjective
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_TwInputs_Move_RealMove_Sb
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2 (NExpTied)
open Formalism.AUTREP (GAf)
open GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SideCopy GlobalTheory.TwInputs.Move.Forms
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCarry
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0}
variable (h : CopyTw D D' ι e) {X : RealSide D} {X' : RealSide D'} (m : RealMove X X' ι) {kKs hk}
  (YS : NX.NExpRealS X.R X.cG (NX.ratDatR X.R X.cG kKs hk)) (hfi : ∀ i x, HEq ((YS.fi i).e x) x)
  (hl : LowIn D) (hl' : LowIn D') {Sb Sb'} (hSb : OverSet D Sb (lowAll D)) (hSb' : OverSet D' Sb' (lowAll D'))
  {hL hL'} (H : HkAd X Sb hL) (H' : HkAd X' Sb' hL')
include hfi hl hl' hSb hSb' H H'

theorem GlobalTheory.HeightCounting.SerCarry.hk_intertwine {i : D.ntw.Tw} {i' : D'.ntw.Tw} (j : Fin D.R.m) (k : ℕ) {P : PlE D.host} {P' : PlE D'.host} (hP : HEq P P')
    (p0 : P ∉ D.ntw.S0 i) (p1 : P' ∉ D'.ntw.S0 i') (p2 : IsSplitPl D'.host P') (p3 : k ≤ D'.R.r)
    (y : ((NX.ratDatR X.R X.cG kKs hk).A ((j : ℕ) + 1)).WK) (hy) :
    ((ks h m YS j).φ ⟨hL ((j : ℕ) + 1) k P y.1, hy⟩).1 = hL' ((j : ℕ) + 1) k P' ((ks h m YS j).φ y).1 := by sorry
