-- Prove2me | Theorems.hex_6b.hex_e6.Thm_GlobalTheory_CompanionTheory_MM_LowerRows_block_mulVec_lower_rows
-- name    : GlobalTheory.CompanionTheory.MM.LowerRows.block_mulVec_lower_rows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:04:20.888803+00:00
-- url     : https://prove2.me/theorems/6be6f554-c8b5-5691-b16e-32d801cc1332
-- title:
--   Lower Rows: block mul Vec lower rows
-- statement:
--   The Lower Rows construction uses the block mul Vec lower rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeImageLowerBlocks.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeImageLowerBlocks.lean#L13-L22

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_c6.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeImageLowerBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LowerRows

theorem GlobalTheory.CompanionTheory.MM.LowerRows.block_mulVec_lower_rows {A : Type} [CommRing A] {n : ℕ} (a b c d : Matrix (Fin n) (Fin n) A)
    (w : Fin (n + n) → A) (i : Fin n) :
    (blk4 a b c d *ᵥ w) (finSumFinEquiv (Sum.inr i)) =
      (c *ᵥ (fun j => w (finSumFinEquiv (Sum.inl j))) +
        d *ᵥ (fun j => w (finSumFinEquiv (Sum.inr j)))) i := by sorry
