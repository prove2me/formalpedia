-- Prove2me | Theorems.hex_74.hex_3d.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_hform_eq
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.hform_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:25.429297+00:00
-- url     : https://prove2.me/theorems/743deaf4-97eb-573d-8f82-45f4366231d1
-- title:
--   Levi: hform eq
-- statement:
--   The Levi construction uses the hform eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L376-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L376-L378

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_91.hex_eb.Thm_GlobalTheory_Mem_ClassFinite_hform_eq
import Theorems.hex_7d.hex_f6.Thm_GlobalTheory_Member_RatElt_hform_eq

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
open GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {K : Type} [Field K] {n m : ℕ}
variable {s : K →+* K} {J : Matrix (Fin n) (Fin n) K} {J' : Matrix (Fin m) (Fin m) K}
  {P : Matrix (Fin n) (Fin m) K} {Q : Matrix (Fin m) (Fin n) K} {x y : Matrix (Fin n) (Fin 1) K}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.hform_eq (s : K →+* K) (J : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    Formalism.UG.hform s J u v = (fun i => s (u i)) ⬝ᵥ (J *ᵥ v) := by sorry
