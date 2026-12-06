-- Prove2me | Theorems.hex_4b.hex_a1.Thm_GlobalTheory_T_haarIntegralNormalizedOpenCompact_eq_finite_level_sum
-- name    : GlobalTheory.T.haarIntegralNormalizedOpenCompact_eq_finite_level_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:07:25.506483+00:00
-- url     : https://prove2.me/theorems/4ba1c0eb-4cac-5bab-b5a8-ec8d045b9cae
-- title:
--   T: haar Integral Normalized Open Compact eq finite level sum
-- statement:
--   The T construction uses the haar Integral Normalized Open Compact eq finite level sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarIntegralNormalizedOpenCompactEqFiniteLevelSuStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarIntegralNormalizedOpenCompactEqFiniteLevelSuStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqFiniteLevelSu
import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_01.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqFiniteLevelSuStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haarIntegralNormalizedOpenCompact_eq_finite_level_sum : ∀ (H : Type) [Group H] (K L : Subgroup H) (u : H → ℂ), L ≤ K → L ≤ rStab u → L.relIndex K ≠ 0 → hint K u = ((L.relIndex K : ℕ) : ℂ)⁻¹ * ∑ᶠ q : H ⧸ L, u q.out := by sorry
