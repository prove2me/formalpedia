-- Prove2me | Theorems.hex_55.hex_58.Thm_GlobalTheory_T_besselStep_coreComponent_mem_depthLatticeGridCore
-- name    : GlobalTheory.T.besselStep_coreComponent_mem_depthLatticeGridCore
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:40:37.599389+00:00
-- url     : https://prove2.me/theorems/5558ff25-19c2-5011-8d49-1e285ffd4a32
-- title:
--   T: bessel Step core Component mem depth Lattice Grid Core
-- statement:
--   The T construction uses the bessel Step core Component mem depth Lattice Grid Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepCoreComponentMemDepthLatticeGridCoreStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepCoreComponentMemDepthLatticeGridCoreStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCoreComponentMemDepthLatticeGridCore
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCoreComponentMemDepthLatticeGridCoreStatement
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselStep_coreComponent_mem_depthLatticeGridCore : OnStd fun {D} _ _ {sc} {G} W F => ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), ∀ u ∈ (pcBF W F ρ h).Γ₀, ((F.oB ρ h).resS (G.V (.core (2 * ρ + 1))) u).1 ∈ latCore G (2 * ρ + 1) := by sorry
