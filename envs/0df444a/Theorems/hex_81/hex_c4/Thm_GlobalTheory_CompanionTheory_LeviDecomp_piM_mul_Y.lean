-- Prove2me | Theorems.hex_81.hex_c4.Thm_GlobalTheory_CompanionTheory_LeviDecomp_piM_mul_Y
-- name    : GlobalTheory.CompanionTheory.LeviDecomp.piM_mul_Y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:31:58.706372+00:00
-- url     : https://prove2.me/theorems/81c4955c-4e49-57e0-9afa-4335600e129e
-- title:
--   Levi Decomp: pi M mul Y
-- statement:
--   The Levi Decomp construction uses the pi M mul Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L29-L31

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviDecomp
variable {n r : ℕ} {R : Type} [CommRing R]
variable {X Y : Matrix (Fin n) (Fin r) R} {Xs Ys : Matrix (Fin r) (Fin n) R}

theorem GlobalTheory.CompanionTheory.LeviDecomp.piM_mul_Y (hxy : Xs * Y = 1) (hyy : Ys * Y = 0) : piM X Y Xs Ys * Y = 0 := by sorry
