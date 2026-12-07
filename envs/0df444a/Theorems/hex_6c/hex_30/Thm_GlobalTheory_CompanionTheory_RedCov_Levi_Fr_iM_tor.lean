-- Prove2me | Theorems.hex_6c.hex_30.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iM_tor
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.Fr.iM_tor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:03.722857+00:00
-- url     : https://prove2.me/theorems/6c30a0f9-6af0-5483-80b6-6c7a18a7f545
-- title:
--   Fr: i M tor
-- statement:
--   The Fr construction uses the i M tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L210-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L210-L224

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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

theorem GlobalTheory.CompanionTheory.RedCov.Levi.Fr.iM_tor (h : Fr s J J' P Q x y) {r : ℕ} {X' Y' : Matrix (Fin m) (Fin r) R} {Xp Yp : Matrix (Fin n) (Fin r) R}
    (hX : P * X' = Xp) (hY : P * Y' = Yp) (D D' : Matrix (Fin r) (Fin r) R) :
    iM P Q (1 + X' * D * (cT s Y' * J') + Y' * D' * (cT s X' * J')) =
      1 + Xp * D * (cT s Yp * J) + Yp * D' * (cT s Xp * J) := by sorry
