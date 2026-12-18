-- Prove2me | Theorems.hex_6a.hex_80.Thm_GlobalTheory_AscFin_LatticeBidual_latRow_bidual
-- name    : GlobalTheory.AscFin.LatticeBidual.latRow_bidual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:28.596485+00:00
-- url     : https://prove2.me/theorems/6a80fc06-f0a9-59cc-b2d1-a40f18058ac5
-- title:
--   Lattice Bidual: lat Row bidual
-- statement:
--   The Lattice Bidual construction uses the lat Row bidual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeFirstRowEqDoubleAnnihilator.lean#L24-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeFirstRowEqDoubleAnnihilator.lean#L24-L57

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittCoreInclusionMemCompletedHomLattice
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_50.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowLocalEqCompletedHomLattice
import Definitions.hex_da.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemLatOIdem
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualFractionalIdealSmulLatticeOfNormOneStatement
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugateInverseStaircaseModulusIdealStatement
import Definitions.hex_b1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowLeSelfDualHomLatticeShiftStatement
import Definitions.hex_e9.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsSelfDualCOfBase
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowZeroLeSelfDualHomLatticeStatement
import Definitions.hex_65.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSmulMemHatLatticeStatement
import Definitions.hex_51.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeFirstRowEqDoubleAnnihilator
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.LatticeBidual

theorem GlobalTheory.AscFin.LatticeBidual.latRow_bidual : All fun {D} _ _ {sc} {G} W _ => ∀ i, i < D.R.m → ∀ u : WO (G.V (.grid (i + 1) 0)) (G.V (.grid i 0)), MxAt (fun _ => True) u → (∀ u' : WO (G.V (.grid (i + 1) 0)) (G.V (.grid i 0)), MxAt (fun _ => True) u' → (∀ v ∈ latRow G i, W.ψ (symplO _ _ v u') = 1) → W.ψ (symplO _ _ u u') = 1) → u ∈ latRow G i := by sorry
