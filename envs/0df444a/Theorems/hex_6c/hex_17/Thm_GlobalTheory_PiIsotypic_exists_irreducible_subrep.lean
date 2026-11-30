-- Prove2me | Theorems.hex_6c.hex_17.Thm_GlobalTheory_PiIsotypic_exists_irreducible_subrep
-- name    : GlobalTheory.PiIsotypic.exists_irreducible_subrep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:37.175226+00:00
-- url     : https://prove2.me/theorems/6c178852-3b2f-576c-8157-2bd5bdffa33a
-- title:
--   Pi Isotypic: exists irreducible subrep
-- statement:
--   The Pi Isotypic construction uses the exists irreducible subrep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotypicFactorOfIsIrreduciblePiFiniteGroups.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotypicFactorOfIsIrreduciblePiFiniteGroups.lean#L15-L52

import Mathlib
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PiIsotypic
open Representation

theorem GlobalTheory.PiIsotypic.exists_irreducible_subrep {K G V : Type} [Field K] [Group G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] (ρ : Representation K G V) :
    ∃ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible := by sorry
