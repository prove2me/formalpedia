-- Prove2me | Theorems.hex_ae.hex_63.Thm_GlobalTheory_FixedVec_exists_irreducible_subrep_fixed
-- name    : GlobalTheory.FixedVec.exists_irreducible_subrep_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:46.999133+00:00
-- url     : https://prove2.me/theorems/ae63ea6c-5a3c-4d26-928d-d7903c862e3c
-- title:
--   Fixed Vec: exists irreducible subrep fixed
-- statement:
--   The Fixed Vec construction uses the exists irreducible subrep fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIrreducibleSubrepWithGroupAlgebraFixed.lean#L5-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIrreducibleSubrepWithGroupAlgebraFixed.lean#L5-L117

import Mathlib
import Definitions.hex_ab.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubrepWithGroupAlgebraFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FixedVec

theorem GlobalTheory.FixedVec.exists_irreducible_subrep_fixed : ∀ (G G' W : Type) [Group G] [Finite G] [Fintype G']
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (i : G' → G) (c : G' → ℂ) (x : W),
    x ≠ 0 → ∑ g, c g • ρ (i g) x = x → ∃ U : Subrepresentation ρ,
      FiniteDimensional ℂ U.toSubmodule ∧ U.toRepresentation.IsIrreducible ∧
      ∃ y : U.toSubmodule, y ≠ 0 ∧ ∑ g, c g • U.toRepresentation (i g) y = y := by sorry
