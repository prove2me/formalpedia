-- Prove2me | Theorems.hex_58.hex_1f.Thm_GlobalTheory_QPl_LastOrb_biComb_aconv
-- name    : GlobalTheory.QPl.LastOrb.biComb_aconv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:08:55.916565+00:00
-- url     : https://prove2.me/theorems/581f348a-0c0a-5f2a-9e38-4608f8b4c139
-- title:
--   Last Orb: bi Comb aconv
-- statement:
--   The Last Orb construction uses the bi Comb aconv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaLiftLastStepsCouplingCosetOrbitInvari.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaLiftLastStepsCouplingCosetOrbitInvari.lean#L108-L119

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_e4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsValueFixedLevelPlaces
import Definitions.hex_6c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDoubleLiftAdditive
import Definitions.hex_61.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegral
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationTwoVariableModelAndLineExte
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_34.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceLastTwoStepEntriesSchwartzBruhat
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftLastStepsCouplingCosetOrbitInvari
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.LastOrb
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.QPl.LastOrb.biComb_aconv {A S X : HSp D} {e : AE D} (hc : cA D e = e) (he : e * e = e) {c₁ d₁ : WO A S →₀ ℂ} {c₂ d₂ : WO S X →₀ ℂ}
    (h₁ : ∀ u ∈ c₁.support, IsHalf (1 - e) u) (h₁' : ∀ u ∈ d₁.support, IsHalf e u)
    (h₂ : ∀ u ∈ c₂.support, IsHalf (1 - e) u) (h₂' : ∀ u ∈ d₂.support, IsHalf e u) (C : WO A S → WO S X → ℂ) :
    biComb ψ A S X (aconv [c₁, d₁]) (aconv [c₂, d₂]) C = biComb ψ A S X c₁ c₂ (biComb ψ A S X d₁ d₂ C) := by sorry
