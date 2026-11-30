-- Prove2me | Theorems.hex_68.hex_14.Thm_GlobalTheory_Shin_IsoPart_exists_irreducible_le
-- name    : GlobalTheory.Shin.IsoPart.exists_irreducible_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:21.495803+00:00
-- url     : https://prove2.me/theorems/681466f9-26ba-5d11-880d-88b6eb38a409
-- title:
--   Iso Part: exists irreducible le
-- statement:
--   The Iso Part construction uses the exists irreducible le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L83-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L83-L110

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
open GlobalTheory.Shin.IsoPart

theorem GlobalTheory.Shin.IsoPart.exists_irreducible_le {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (C : Subrepresentation ρ) (hC : C.toSubmodule ≠ ⊥) :
    ∃ A : Subrepresentation ρ, A.toSubmodule ≠ ⊥ ∧ A.toSubmodule ≤ C.toSubmodule ∧
      A.toRepresentation.IsIrreducible := by sorry
