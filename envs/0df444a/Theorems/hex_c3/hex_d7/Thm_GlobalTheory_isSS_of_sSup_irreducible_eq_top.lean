-- Prove2me | Theorems.hex_c3.hex_d7.Thm_GlobalTheory_isSS_of_sSup_irreducible_eq_top
-- name    : GlobalTheory.isSS_of_sSup_irreducible_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:38.62417+00:00
-- url     : https://prove2.me/theorems/c3d79173-27f1-4366-8827-ce85e721b9c9
-- title:
--   Global Theory: is SS of s Sup irreducible eq top
-- statement:
--   The Global Theory construction uses the is SS of s Sup irreducible eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfSimpleSSup.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfSimpleSSup.lean#L7-L33

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.isSS_of_sSup_irreducible_eq_top {k Γ : Type} [Field k] [Group Γ] {V : Type}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k Γ V)
    (S : Set (Submodule k V))
    (hS : ∀ U ∈ S, Stable ρ U ∧ ∀ U' : Submodule k V, U' ≤ U → Stable ρ U' → U' = ⊥ ∨ U' = U)
    (htop : sSup S = ⊤) : IsSS ρ := by sorry
