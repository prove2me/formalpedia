-- Prove2me | Theorems.hex_6a.hex_2d.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_shear_mem
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.shear_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:04:15.117483+00:00
-- url     : https://prove2.me/theorems/6a2d7704-3dd6-522a-a666-84d669c8d727
-- title:
--   Bad: shear mem
-- statement:
--   The Bad construction uses the shear mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L156-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L156-L203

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
variable {K W : Type} [CommRing K] [Fintype W] [DecidableEq W] {n M : ℕ}

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.shear_mem (κ : K ≃+* (W → ℂ)) (w : W) (a : Fin n) (s t : Fin n → ℂ) {R ε L : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hR : 0 ≤ R) (hLε : 4 * n * R ≤ L * ε) (hsa : s a = 1)
    (hst : ∀ b, ‖s b - t b‖ ≤ 2 / L) {X : Fin n → Fin M → K}
    (hX : X ∈ boxK κ (fun _ _ => R)) (hN : X ∈ nearK κ w s ε) :
    shearK a (sig κ w a t) X ∈ boxK κ (rad R ε a w) := by sorry
