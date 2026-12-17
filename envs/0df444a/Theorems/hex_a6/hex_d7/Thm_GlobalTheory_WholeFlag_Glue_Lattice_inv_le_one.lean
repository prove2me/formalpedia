-- Prove2me | Theorems.hex_a6.hex_d7.Thm_GlobalTheory_WholeFlag_Glue_Lattice_inv_le_one
-- name    : GlobalTheory.WholeFlag.Glue.Lattice.inv_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:20:33.997835+00:00
-- url     : https://prove2.me/theorems/a6d75291-e23f-557d-a864-1a8fad60a3a0
-- title:
--   Lattice: inv le one
-- statement:
--   The Lattice construction uses the inv le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompareFrames.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompareFrames.lean#L45-L57

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_e9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompareFrames
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.Lattice
variable {K : Type} [Field K]

theorem GlobalTheory.WholeFlag.Glue.Lattice.inv_le_one (w : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ x, x ∈ O ↔ w x ≤ 1) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ r c, w (M r c) ≤ 1) (hd : w M.det = 1) (r c : Fin n) :
    w (M⁻¹ r c) ≤ 1 := by sorry
