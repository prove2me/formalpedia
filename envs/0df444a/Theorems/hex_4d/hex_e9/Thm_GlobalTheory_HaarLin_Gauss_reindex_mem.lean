-- Prove2me | Theorems.hex_4d.hex_e9.Thm_GlobalTheory_HaarLin_Gauss_reindex_mem
-- name    : GlobalTheory.HaarLin.Gauss.reindex_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:04.212476+00:00
-- url     : https://prove2.me/theorems/4de975a0-33f9-5a50-9a36-22963d37668a
-- title:
--   Gauss: reindex mem
-- statement:
--   The Gauss construction uses the reindex mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableRangeOneDetUnitElementary.lean#L95-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableRangeOneDetUnitElementary.lean#L95-L110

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

theorem GlobalTheory.HaarLin.Gauss.reindex_mem {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (e : κ ≃ κ')
    {A : Matrix κ κ R} (hA : A ∈ TD R κ) : A.submatrix e.symm e.symm ∈ TD R κ' := by sorry
