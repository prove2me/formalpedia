-- Prove2me | Theorems.hex_92.hex_99.Thm_GlobalTheory_CompanionTheory_LeviDecomp_mul_piM_mul
-- name    : GlobalTheory.CompanionTheory.LeviDecomp.mul_piM_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:20.287349+00:00
-- url     : https://prove2.me/theorems/9299911b-8f03-5e6f-b08b-38000cf967be
-- title:
--   Levi Decomp: mul pi M mul
-- statement:
--   The Levi Decomp construction uses the mul pi M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L48-L55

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

theorem GlobalTheory.CompanionTheory.LeviDecomp.mul_piM_mul {g h : Matrix (Fin n) (Fin n) R} {B C : Matrix (Fin r) (Fin r) R} (hxx : Xs * X = 0)
    (hxy : Xs * Y = 1) (hgh : g * h = 1) (hgX : g * X = X * B) (hC : Xs * h = C * Xs) :
    g * (piM X Y Xs Ys * (h * piM X Y Xs Ys)) =
      piM X Y Xs Ys - X * (B * (Ys * (h * piM X Y Xs Ys))) := by sorry
