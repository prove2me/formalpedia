-- Prove2me | Theorems.hex_85.hex_fe.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mul_diag_mul
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.mul_diag_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:44.408902+00:00
-- url     : https://prove2.me/theorems/85fe51ef-1fc7-56ab-9139-334daaa35f37
-- title:
--   Levi: mul diag mul
-- statement:
--   The Levi construction uses the mul diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L281-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L281-L285

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
variable {R : Type} [CommRing R] {n m : ℕ}
variable {s : R →+* R} {J : Matrix (Fin n) (Fin n) R} {J' : Matrix (Fin m) (Fin m) R}
  {P : Matrix (Fin n) (Fin m) R} {Q : Matrix (Fin m) (Fin n) R} {x y : Matrix (Fin n) (Fin 1) R}
variable {r : ℕ}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.mul_diag_mul {k l : Type} (X : Matrix k (Fin (r + 1)) R) (d : Fin (r + 1) → R) (Z : Matrix (Fin (r + 1)) l R) :
    X * diagonal d * Z = hd X * (diagonal fun _ : Fin 1 => d 0) * Z.submatrix (fun _ : Fin 1 => 0) id +
      tl X * diagonal (fun i : Fin r => d i.succ) * Z.submatrix Fin.succ id := by sorry
