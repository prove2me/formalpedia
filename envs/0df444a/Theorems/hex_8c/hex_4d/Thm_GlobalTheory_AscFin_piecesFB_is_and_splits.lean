-- Prove2me | Theorems.hex_8c.hex_4d.Thm_GlobalTheory_AscFin_piecesFB_is_and_splits
-- name    : GlobalTheory.AscFin.piecesFB_is_and_splits
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:08:42.846759+00:00
-- url     : https://prove2.me/theorems/8c4d9f84-9a32-5057-bc54-0d6f09a36935
-- title:
--   Asc Fin: pieces FB is and splits
-- statement:
--   The Asc Fin construction uses the pieces FB is and splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiStepPiecesAdmissibleSplits.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiStepPiecesAdmissibleSplits.lean#L19-L25

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesFiniteAdelicLatticesStatement
import Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselPiecesMutualAnnihilatorsStatement
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilatorsStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialFourierJacobiStepStatement
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselCorePieceNonzeroVacuumStatement
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepPiecesAdmissibleSplits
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
open GlobalTheory GlobalTheory.AscFin

theorem GlobalTheory.AscFin.piecesFB_is_and_splits : OnStd fun {D} _ _ {sc} {G} W F => ∀ σ (h : 2 * (σ + 1) + 2 ≤ D.R.m) (h' : 2 * σ + 2 ≤ D.R.m), (pcFB W F σ h h').Is (F.dJ (σ + 1) h) (F.dB σ h') (xFB F σ h') W.ψ ∧ Splits (F.dJ (σ + 1) h) (F.dB σ h') (pcFB W F σ h h') (xFB F σ h') 0 W.ψ (latRow G (2 * σ + 2)) := by sorry
