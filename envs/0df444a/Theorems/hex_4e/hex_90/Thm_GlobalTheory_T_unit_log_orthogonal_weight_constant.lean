-- Prove2me | Theorems.hex_4e.hex_90.Thm_GlobalTheory_T_unit_log_orthogonal_weight_constant
-- name    : GlobalTheory.T.unit_log_orthogonal_weight_constant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:38:11.406983+00:00
-- url     : https://prove2.me/theorems/4e904bb9-4e8d-4511-8fa0-999f00fb2c83
-- title:
--   T: unit log orthogonal weight constant
-- statement:
--   The T construction uses the unit log orthogonal weight constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/UnitLogOrthogonalWeightConstantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/UnitLogOrthogonalWeightConstantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstant
import Mathlib
import Definitions.hex_32.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unit_log_orthogonal_weight_constant : ∀ (F : Type) [Field F] [NumberField F] (m : (F →+* ℂ) → ℝ), (∀ sg, m (ComplexEmbedding.conjugate sg) = m sg) → (∀ θ : (𝓞 F)ˣ, ∑ sg : F →+* ℂ, Real.log ‖sg ((θ : 𝓞 F) : F)‖ * m sg = 0) → ∀ sg sg', m sg = m sg' := by sorry
