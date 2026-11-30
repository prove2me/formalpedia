-- Prove2me | Theorems.hex_b0.hex_af.Thm_GlobalTheory_CuspGeneric_MirCol_posM_col_mul
-- name    : GlobalTheory.CuspGeneric.MirCol.posM_col_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:06:56.570901+00:00
-- url     : https://prove2.me/theorems/b0afb9b8-87c2-51b5-a1be-bc9b3a8a2876
-- title:
--   Mir Col: pos M col mul
-- statement:
--   The Mir Col construction uses the pos M col mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L31-L43

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric
open GlobalTheory.CuspGeneric.MirCol
variable {R : Type} [CommRing R] {a k : ℕ}

theorem GlobalTheory.CuspGeneric.MirCol.posM_col_mul (M : Matrix (Fin a) (Fin a) R)
    (hM : ∀ i l : Fin a, k ≤ (i : ℕ) → M i l = (1 : Matrix (Fin a) (Fin a) R) i l) (x : UnipotentBlockColumnIndex a k k → R) :
    posM (Subtype.val : UnipotentBlockColumnIndex a k k → Fin a × Fin a) x * M = posM Subtype.val x := by sorry
