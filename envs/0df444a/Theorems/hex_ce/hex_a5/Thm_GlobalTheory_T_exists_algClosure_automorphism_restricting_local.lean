-- Prove2me | Theorems.hex_ce.hex_a5.Thm_GlobalTheory_T_exists_algClosure_automorphism_restricting_local
-- name    : GlobalTheory.T.exists_algClosure_automorphism_restricting_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:20:09.68534+00:00
-- url     : https://prove2.me/theorems/cea58687-c385-4c7f-a737-c88360e1048c
-- title:
--   T: exists alg Closure automorphism restricting local
-- statement:
--   The T construction uses the exists alg Closure automorphism restricting local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlgClosureAutomorphismRestrictingLocalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlgClosureAutomorphismRestrictingLocalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureAutomorphismRestrictingLocal
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureAutomorphismRestrictingLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algClosure_automorphism_restricting_local : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (A : ValuationSubring Ω) (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl, (∀ x, x ∈ A ↔ IsInt p (j x)) → ∀ g : Gal p Ωl, ∃ s : Ω ≃ₐ[ℚ] Ω, Stab A s ∧ ∀ x, g (j x) = j (s x) := by sorry
