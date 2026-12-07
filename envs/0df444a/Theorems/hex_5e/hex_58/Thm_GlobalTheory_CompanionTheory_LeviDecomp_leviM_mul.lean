-- Prove2me | Theorems.hex_5e.hex_58.Thm_GlobalTheory_CompanionTheory_LeviDecomp_leviM_mul
-- name    : GlobalTheory.CompanionTheory.LeviDecomp.leviM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:47.368808+00:00
-- url     : https://prove2.me/theorems/5e580fce-eedf-5bfd-9161-4f1c60ff1e4c
-- title:
--   Levi Decomp: levi M mul
-- statement:
--   The Levi Decomp construction uses the levi M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L64-L94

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

theorem GlobalTheory.CompanionTheory.LeviDecomp.leviM_mul {g h : Matrix (Fin n) (Fin n) R} {D Di D' Di' : Matrix (Fin r) (Fin r) R} (hxx : Xs * X = 0)
    (hxy : Xs * Y = 1) (hyx : Ys * X = 1) (hyy : Ys * Y = 0) (h1 : D * Di = 1) (h2 : D' * Di' = 1)
    (hs : piM X Y Xs Ys * (g * (piM X Y Xs Ys * (h * piM X Y Xs Ys))) = piM X Y Xs Ys) :
    leviM X Y Xs Ys D D' g * leviM X Y Xs Ys Di Di' h = 1 := by sorry
