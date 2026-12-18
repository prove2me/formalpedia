-- Prove2me | Theorems.hex_78.hex_7c.Thm_GlobalTheory_T_coboundary_of_uniform_limit_coboundaries
-- name    : GlobalTheory.T.coboundary_of_uniform_limit_coboundaries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:52:23.387799+00:00
-- url     : https://prove2.me/theorems/787c37f2-bf1c-56fd-b15b-a32469e53bda
-- title:
--   T: coboundary of uniform limit coboundaries
-- statement:
--   The T construction uses the coboundary of uniform limit coboundaries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryOfUniformLimitCoboundariesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryOfUniformLimitCoboundariesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_31.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfUniformLimitCoboundaries
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfUniformLimitCoboundariesStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coboundary_of_uniform_limit_coboundaries : ∀ {𝕜 : Type} [NormedField 𝕜] {Γ : Type} (H : Set Γ) (k f : Γ → 𝕜), (∃ s ∈ H, k s ≠ 1) → (∀ ε : ℝ, 0 < ε → ∃ X : 𝕜, ∀ s ∈ H, ‖f s - (k s * X - X)‖ ≤ ε) → ∃ X : 𝕜, ∀ s ∈ H, f s = k s * X - X := by sorry
