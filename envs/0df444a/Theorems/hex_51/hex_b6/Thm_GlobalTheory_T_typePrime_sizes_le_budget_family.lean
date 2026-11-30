-- Prove2me | Theorems.hex_51.hex_b6.Thm_GlobalTheory_T_typePrime_sizes_le_budget_family
-- name    : GlobalTheory.T.typePrime_sizes_le_budget_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:02:05.319947+00:00
-- url     : https://prove2.me/theorems/51b61a54-0664-5cf4-8c84-8e4c2d837e55
-- title:
--   T: type Prime sizes le budget family
-- statement:
--   The T construction uses the type Prime sizes le budget family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePrimeSizesLeBudgetFamilyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePrimeSizesLeBudgetFamilyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_09.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_2c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.typePrime_sizes_le_budget_family : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → DGamSize Fm → ∀ Cd : ℝ, ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.TypePrimeSizeBound (Fm.D x i) (Fm.L x i) Fm.cX.err Cd C := by sorry
