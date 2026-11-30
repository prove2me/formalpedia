-- Prove2me | Theorems.hex_9a.hex_50.Thm_GlobalTheory_cayleyInv_det_one_sub
-- name    : GlobalTheory.cayleyInv_det_one_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:07:52.370401+00:00
-- url     : https://prove2.me/theorems/9a502f0d-883d-4dd8-a140-12be10fdef49
-- title:
--   Global Theory: cayley Inv det one sub
-- statement:
--   The Global Theory construction uses the cayley Inv det one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryFamilyEqCayleyOfSkewFamily.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryFamilyEqCayleyOfSkewFamily.lean#L24-L31

import Mathlib
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFamilyEqCayleyOfSkewFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory
variable {n : ℕ}

theorem GlobalTheory.cayleyInv_det_one_sub (X : Matrix (Fin n) (Fin n) ℂ) (hu : IsUnit (X + 1).det) :
    IsUnit (1 - (X - 1) * (X + 1)⁻¹).det := by sorry
