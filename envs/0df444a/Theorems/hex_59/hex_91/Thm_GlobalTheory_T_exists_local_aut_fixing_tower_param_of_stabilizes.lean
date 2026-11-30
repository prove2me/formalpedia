-- Prove2me | Theorems.hex_59.hex_91.Thm_GlobalTheory_T_exists_local_aut_fixing_tower_param_of_stabilizes
-- name    : GlobalTheory.T.exists_local_aut_fixing_tower_param_of_stabilizes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:29.523847+00:00
-- url     : https://prove2.me/theorems/5991a2b7-1f18-5829-8d09-e9df6cd257a4
-- title:
--   T: exists local aut fixing tower param of stabilizes
-- statement:
--   The T construction uses the exists local aut fixing tower param of stabilizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLocalAutFixingTowerParamOfStabilizesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLocalAutFixingTowerParamOfStabilizesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalAutFixingTowerParamOfStabilizes
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalAutFixingTowerParamOfStabilizesStatement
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

theorem GlobalTheory.T.exists_local_aut_fixing_tower_param_of_stabilizes : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (A : ValuationSubring Ω) (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl, (∀ x, x ∈ A ↔ IsInt p (j x)) → ∀ (T : GlobalTheory.K5.Tower p Ωl) (n : ℕ) (s : Ω ≃ₐ[ℚ] Ω), Stab A s → ∃ g : Gal p Ωl, g (T.qq n) = T.qq n ∧ ∀ x, g (j x) = j (s x) := by sorry
