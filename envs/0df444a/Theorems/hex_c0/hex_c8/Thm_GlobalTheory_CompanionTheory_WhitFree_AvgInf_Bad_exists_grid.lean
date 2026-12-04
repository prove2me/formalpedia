-- Prove2me | Theorems.hex_c0.hex_c8.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_exists_grid
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.exists_grid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:05:06.431433+00:00
-- url     : https://prove2.me/theorems/c0c8680a-16d3-5b43-b3fd-d8f4613e41b5
-- title:
--   Bad: exists grid
-- statement:
--   The Bad construction uses the exists grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L69-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L69-L93

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.exists_grid {L : ℕ} (hL : 0 < L) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ g ∈ grid L, ‖z - g‖ ≤ 2 / L := by sorry
