-- Prove2me | Theorems.hex_55.hex_43.Thm_ReciprocityTheory_PGsh_Up_matV_mulVec
-- name    : ReciprocityTheory.PGsh.Up.matV_mulVec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:17:37.662312+00:00
-- url     : https://prove2.me/theorems/5543e8bd-279e-47cb-9e51-41a02477a194
-- title:
--   Up: mat V mul Vec
-- statement:
--   The Up construction uses the mat V mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/DualLenStatement.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/DualLenStatement.lean#L53-L67

import Definitions.hex_5a.hex_28.Def_ReciprocityTheory_DualLattices_ExistsFromRowsMulVecIff
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_52.hex_f3.Def_ReciprocityTheory_DualLattices_DualLenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
variable {R : Type} [CommRing R] {g d : ℕ} (P : Matrix (Fin g) (Fin g) R) (hP : P * P = P)
  (φ : LinearMap.range (Matrix.mulVecLin P) ≃ₗ[R] (Fin d → R))

theorem ReciprocityTheory.PGsh.Up.matV_mulVec (w : Fin g → R) :
    matV P φ *ᵥ w = φ ⟨P *ᵥ w, ⟨_, rfl⟩⟩ := by sorry
