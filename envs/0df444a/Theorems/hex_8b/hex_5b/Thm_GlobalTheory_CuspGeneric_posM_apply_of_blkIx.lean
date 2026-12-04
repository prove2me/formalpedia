-- Prove2me | Theorems.hex_8b.hex_5b.Thm_GlobalTheory_CuspGeneric_posM_apply_of_blkIx
-- name    : GlobalTheory.CuspGeneric.posM_apply_of_blkIx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:39.41555+00:00
-- url     : https://prove2.me/theorems/8b5bb613-527a-5f6a-b881-736f542f49a3
-- title:
--   Cusp Generic: pos M apply of blk Ix
-- statement:
--   The Cusp Generic construction uses the pos M apply of blk Ix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean#L18-L35

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_d6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep MeasureTheory
open GlobalTheory GlobalTheory.CuspGeneric

theorem GlobalTheory.CuspGeneric.posM_apply_of_blkIx {R : Type} [CommRing R] {a r m : ℕ} (x : UnipotentBlockColumnIndex a r m → R) (i j : Fin a) :
    posM Subtype.val x i j = if h : (i : ℕ) < r ∧ r ≤ (j : ℕ) ∧ (j : ℕ) ≤ m then x ⟨(i, j), h⟩ else 0 := by sorry
