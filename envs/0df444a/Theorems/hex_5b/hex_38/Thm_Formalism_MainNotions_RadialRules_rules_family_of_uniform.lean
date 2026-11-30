-- Prove2me | Theorems.hex_5b.hex_38.Thm_Formalism_MainNotions_RadialRules_rules_family_of_uniform
-- name    : Formalism.MainNotions.RadialRules.rules_family_of_uniform
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:04.943308+00:00
-- url     : https://prove2.me/theorems/5b38933d-d90c-5e7b-a6e6-c07d58ce5149
-- title:
--   Radial Rules: rules family of uniform
-- statement:
--   The Radial Rules construction uses the rules family of uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialRules.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialRules.lean#L140-L147

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRules
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.MainNotions.RadialRules.rules_family_of_uniform (H : UniformExportStatement) (CB Ca : ℝ) : ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ C1 : ℝ, ∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps),
    KudlaFamilyStatement Fm CB Ca C C1 := by sorry
