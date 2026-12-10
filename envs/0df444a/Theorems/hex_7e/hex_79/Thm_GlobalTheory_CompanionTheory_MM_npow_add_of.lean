-- Prove2me | Theorems.hex_7e.hex_79.Thm_GlobalTheory_CompanionTheory_MM_npow_add_of
-- name    : GlobalTheory.CompanionTheory.MM.npow_add_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:31:20.554341+00:00
-- url     : https://prove2.me/theorems/7e799002-8bda-5552-a58f-45f77b134462
-- title:
--   MM: npow add of
-- statement:
--   The MM construction uses the npow add of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPull.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPull.lean#L26-L28

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_b4.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqThetaPartNondegenerate
import Definitions.hex_5a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightKInvariance
import Definitions.hex_dc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSchwartzAOfIsMonoFock
import Definitions.hex_32.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.MM.npow_add_of (x : ℝ≥0) (hx : x ≠ 0) (s t : ℂ) : npow x (s + t) = npow x s * npow x t := by sorry
