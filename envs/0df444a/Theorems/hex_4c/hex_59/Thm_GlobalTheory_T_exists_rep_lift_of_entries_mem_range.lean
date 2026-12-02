-- Prove2me | Theorems.hex_4c.hex_59.Thm_GlobalTheory_T_exists_rep_lift_of_entries_mem_range
-- name    : GlobalTheory.T.exists_rep_lift_of_entries_mem_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:38:34.957077+00:00
-- url     : https://prove2.me/theorems/4c59d065-9218-596a-a49e-1647be9f4a1d
-- title:
--   T: exists rep lift of entries mem range
-- statement:
--   The T construction uses the exists rep lift of entries mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftRepOfEntriesInImageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftRepOfEntriesInImageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftRepOfEntriesInImage
import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_1c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftRepOfEntriesInImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rep_lift_of_entries_mem_range : ∀ {k L Γ : Type} [Field k] [Field L] [Group Γ] (f : k →+* L) {b : ℕ} (τ : Γ →* GL (Fin b) L), (∀ g i j, ∃ x, f x = ((τ g : GL (Fin b) L) : Matrix (Fin b) (Fin b) L) i j) → ∃ σ : Γ →* GL (Fin b) k, mapRep f σ = τ := by sorry
