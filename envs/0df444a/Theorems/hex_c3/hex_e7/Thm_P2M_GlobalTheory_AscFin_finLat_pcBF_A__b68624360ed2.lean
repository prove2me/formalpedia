-- Prove2me | Theorems.hex_c3.hex_e7.Thm_P2M_GlobalTheory_AscFin_finLat_pcBF_A__b68624360ed2
-- name    : P2M_GlobalTheory_AscFin_finLat_pcBF_A__b68624360ed2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:58:18.144704+00:00
-- url     : https://prove2.me/theorems/c3e7835a-a803-5e61-9a13-400527da6f37
-- title:
--   P2 M Global Theory Asc Fin fin Lat pc BF A  b68624360ed2: P2 M Global Theory Asc Fin fin Lat pc BF A  b68624360ed2
-- statement:
--   The P2 M Global Theory Asc Fin fin Lat pc BF A  b68624360ed2 construction uses the P2 M Global Theory Asc Fin fin Lat pc BF A  b68624360ed2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteLatticeStandardParabolic.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteLatticeStandardParabolic.lean#L49-L54

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_5d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLatticeStandardParabolic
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
open GlobalTheory.AscFin.PieceA

theorem P2M_GlobalTheory_AscFin_finLat_pcBF_A__b68624360ed2 : OnStd fun {D} _ _ {sc} {G} W F => ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), FinLat (pcBF W F ρ h).A₁ := by sorry

alias «GlobalTheory».«AscFin».«finLat_pcBF_A₁» := P2M_GlobalTheory_AscFin_finLat_pcBF_A__b68624360ed2
