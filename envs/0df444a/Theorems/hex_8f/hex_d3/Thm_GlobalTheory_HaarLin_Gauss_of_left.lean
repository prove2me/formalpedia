-- Prove2me | Theorems.hex_8f.hex_d3.Thm_GlobalTheory_HaarLin_Gauss_of_left
-- name    : GlobalTheory.HaarLin.Gauss.of_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:42.499452+00:00
-- url     : https://prove2.me/theorems/8fd3ee9d-9ea2-5958-86bb-a97243a75a96
-- title:
--   Gauss: of left
-- statement:
--   The Gauss construction uses the of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableRangeOneDetUnitElementary.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableRangeOneDetUnitElementary.lean#L36-L41

import Mathlib
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HaarLin
open GlobalTheory GlobalTheory.HaarLin GlobalTheory.HaarLin.Gauss
open Matrix
variable {R : Type} [CommRing R]

theorem GlobalTheory.HaarLin.Gauss.of_left {κ : Type} [Fintype κ] [DecidableEq κ] {E M : Matrix κ κ R} (hE : E ∈ TD R κ)
    (hM : IsUnit M.det) (h : IsUnit (E * M).det → E * M ∈ TD R κ) : M ∈ TD R κ := by sorry
