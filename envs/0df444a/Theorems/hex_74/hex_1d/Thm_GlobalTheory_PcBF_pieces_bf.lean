-- Prove2me | Theorems.hex_74.hex_1d.Thm_GlobalTheory_PcBF_pieces_bf
-- name    : GlobalTheory.PcBF.pieces_bf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:52:44.41369+00:00
-- url     : https://prove2.me/theorems/741da8d6-9707-5b4c-b8b7-c0882b0b611c
-- title:
--   Pc BF: pieces bf
-- statement:
--   The Pc BF construction uses the pieces bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselToFourierJacobiMixedPiecesAdmissible.lean#L50-L66

import Mathlib
import Definitions.hex_67.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLatticeStandardParabolicStatement
import Definitions.hex_47.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiAnnihilatorPieceCompactOpenStatement
import Definitions.hex_e6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBFiniteAdelicLatticesStatement
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BidualityDepthLatticePieceBesselStepStatement
import Definitions.hex_2e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepPiecesBMutualAnnihilatorsStatement
import Definitions.hex_d4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialBesselStepUnitriangularStatement
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCorePieceFiniteNonzeroVacuumStatement
import Definitions.hex_28.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiDepthLatticeSplitsStatement
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ec.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiMixedPiecesAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt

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
open GlobalTheory GlobalTheory.PcBF

theorem GlobalTheory.PcBF.pieces_bf : OnStd fun {D} _ _ {sc} {G} W F => ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), (pcBF W F ρ h).Is (F.dB ρ h) (F.dJ ρ h) (xZero (F.dJ ρ h)) W.ψ ∧ Splits (F.dB ρ h) (F.dJ ρ h) (pcBF W F ρ h) (xZero (F.dJ ρ h)) (yBF F ρ h) W.ψ (latRow G (2 * ρ + 1)) := by sorry
