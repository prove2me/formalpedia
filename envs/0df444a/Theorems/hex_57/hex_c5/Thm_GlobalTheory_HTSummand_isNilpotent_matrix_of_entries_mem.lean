-- Prove2me | Theorems.hex_57.hex_c5.Thm_GlobalTheory_HTSummand_isNilpotent_matrix_of_entries_mem
-- name    : GlobalTheory.HTSummand.isNilpotent_matrix_of_entries_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:39:33.120923+00:00
-- url     : https://prove2.me/theorems/57c537b4-1cda-504e-98ee-a3c086ea4dea
-- title:
--   HTSummand: is Nilpotent matrix of entries mem
-- statement:
--   The HTSummand construction uses the is Nilpotent matrix of entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveTensorOfFibreProjective.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveTensorOfFibreProjective.lean#L13-L27

import Mathlib
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveTensorOfFibreProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTSummand

theorem GlobalTheory.HTSummand.isNilpotent_matrix_of_entries_mem {R : Type*} [CommRing R] {n : ℕ} (I : Ideal R) (N : ℕ)
    (hN : I ^ N = ⊥) (M : Matrix (Fin n) (Fin n) R) (hM : ∀ i j, M i j ∈ I) : IsNilpotent M := by sorry
