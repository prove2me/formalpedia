-- Prove2me | Theorems.hex_69.hex_b1.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_nice_conj
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.Fr.nice_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:40.794769+00:00
-- url     : https://prove2.me/theorems/69b13e4a-83ba-501d-be82-09d66eaf0f19
-- title:
--   Fr: nice conj
-- statement:
--   The Fr construction uses the nice conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L200-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L200-L206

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
variable {M M' : Matrix (Fin n) (Fin n) R} {β β' : R}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.Fr.nice_conj (h : Fr s J J' P Q x y) {N : Matrix (Fin n) (Fin n) R} {u : R} {c : Matrix (Fin 1) (Fin m) R}
    (hx : N * x = u • x) (hP : N * P = P + x * c) {g g' : Matrix (Fin m) (Fin m) R} (hg : g' * g = 1) :
    iM P Q g' * N * iM P Q g * x = u • x ∧ iM P Q g' * N * iM P Q g * P = P + x * (c * g) := by sorry
