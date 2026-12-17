-- Prove2me | Theorems.hex_d5.hex_a4.Thm_GlobalTheory_RingChain_MatFrob_exists_mul_add
-- name    : GlobalTheory.RingChain.MatFrob.exists_mul_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:47.78756+00:00
-- url     : https://prove2.me/theorems/d5a425dd-2294-5343-baaa-d5437a588000
-- title:
--   Mat Frob: exists mul add
-- statement:
--   The Mat Frob construction uses the exists mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L131-L140

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.RingChain.FrobLin Matrix
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MatFrob
variable {A : Type} [CommRing A] {p : ℕ} {m r m₂ r₂ : ℕ}

theorem GlobalTheory.RingChain.MatFrob.exists_mul_add {n : ℕ} (a : A) (R : Matrix (Fin m) (Fin r) A) (X : Matrix (Fin m) (Fin n) A)
    (h : ∀ c, X *ᵥ c ∈ LinearMap.range (Matrix.mulVecLin R) ⊔ a • ⊤) : ∃ C D, R * C + a • D = X := by sorry
