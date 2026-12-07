-- Prove2me | Theorems.hex_71.hex_19.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mul_blk
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.mul_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:32.496752+00:00
-- url     : https://prove2.me/theorems/71198626-2076-5966-afac-ad3d9ceb4c91
-- title:
--   Levi: mul blk
-- statement:
--   The Levi construction uses the mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L269-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L269-L273

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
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

theorem GlobalTheory.CompanionTheory.RedCov.Levi.mul_blk {k : Type} (X : Matrix k (Fin (r + 1)) R) (d : R) (c : Matrix (Fin 1) (Fin r) R) (B : Matrix (Fin r) (Fin r) R) :
    hd (X * blk d c B) = d • hd X ∧ tl (X * blk d c B) = hd X * c + tl X * B := by sorry
