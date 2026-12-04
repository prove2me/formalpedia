-- Prove2me | Theorems.hex_72.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_star_eq_inv_of_pow_one
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.star_eq_inv_of_pow_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:08.85616+00:00
-- url     : https://prove2.me/theorems/7241f0c6-0044-5646-82ed-e10bbce334e5
-- title:
--   Div Passage2: star eq inv of pow one
-- statement:
--   The Div Passage2 construction uses the star eq inv of pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L37-L41

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ]

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.star_eq_inv_of_pow_one {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : star z = z⁻¹ := by sorry
