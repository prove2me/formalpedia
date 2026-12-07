-- Prove2me | Theorems.hex_d8.hex_e3.Thm_GlobalTheory_CompanionTheory_LeviDecomp_cT_leviM_mul
-- name    : GlobalTheory.CompanionTheory.LeviDecomp.cT_leviM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:42.228648+00:00
-- url     : https://prove2.me/theorems/d8e34cc1-dbff-5896-b575-028e9984bbde
-- title:
--   Levi Decomp: c T levi M mul
-- statement:
--   The Levi Decomp construction uses the c T levi M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L153-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicLeviDecomposition.lean#L153-L170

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
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {X Y : Matrix (Fin n) (Fin r) R}

theorem GlobalTheory.CompanionTheory.LeviDecomp.cT_leviM_mul (hF : PFr s Jm X Y) {g h : Matrix (Fin n) (Fin n) R} (D D' : Matrix (Fin r) (Fin r) R)
    (hgJ : cT s g * Jm = Jm * h) :
    cT s (leviM X Y (cT s X * Jm) (cT s Y * Jm) D D' g) * Jm =
      Jm * leviM X Y (cT s X * Jm) (cT s Y * Jm) (cT s D') (cT s D) h := by sorry
