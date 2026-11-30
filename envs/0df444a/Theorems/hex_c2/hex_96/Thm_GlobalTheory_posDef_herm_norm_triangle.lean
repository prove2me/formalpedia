-- Prove2me | Theorems.hex_c2.hex_96.Thm_GlobalTheory_posDef_herm_norm_triangle
-- name    : GlobalTheory.posDef_herm_norm_triangle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:26.64414+00:00
-- url     : https://prove2.me/theorems/c2966cd9-7c0f-4e68-90de-d26403e0efa7
-- title:
--   Global Theory: pos Def herm norm triangle
-- statement:
--   The Global Theory construction uses the pos Def herm norm triangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianNormTriangleInequality.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianNormTriangleInequality.lean#L7-L21

import Mathlib
import Definitions.hex_82.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory

theorem GlobalTheory.posDef_herm_norm_triangle :
    ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ), Hm.PosDef →
      √(((a + b) ⬝ᵥ Hm.mulVec (star (a + b))).re) ≤
        √((a ⬝ᵥ Hm.mulVec (star a)).re) + √((b ⬝ᵥ Hm.mulVec (star b)).re) := by sorry
