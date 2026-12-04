-- Prove2me | Theorems.hex_8e.hex_b0.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_prod_rad_le
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.prod_rad_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:06:16.414682+00:00
-- url     : https://prove2.me/theorems/8eb0cda7-9aec-52e2-a1f7-c2ecd95be193
-- title:
--   Bad: prod rad le
-- statement:
--   The Bad construction uses the prod rad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L210-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L210-L230

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.prod_rad_le {R ε : ℝ} (hR : 1 ≤ R) (a : Fin n) (w : W) (m : ℕ) :
    ∏ b, ∏ v, ENNReal.ofReal (rad R ε a w b v) ^ m
      ≤ ENNReal.ofReal (2 * ε) ^ m * (ENNReal.ofReal R ^ m) ^ (n * Fintype.card W) := by sorry
