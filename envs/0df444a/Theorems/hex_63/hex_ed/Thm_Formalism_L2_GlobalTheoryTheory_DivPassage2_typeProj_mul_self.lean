-- Prove2me | Theorems.hex_63.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_mul_self
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_mul_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:58:02.471103+00:00
-- url     : https://prove2.me/theorems/63edfce7-ffeb-5f18-951c-75035f2c37f4
-- title:
--   Div Passage2: type Proj mul self
-- statement:
--   The Div Passage2 construction uses the type Proj mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L85-L90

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
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_mul_self [CharZero K] (ρ : Γ →* Matrix (Fin n) (Fin n) K) (H : Subgroup Γ) (χ : H →* Kˣ) :
    typeProj ρ H χ * typeProj ρ H χ = typeProj ρ H χ := by sorry
