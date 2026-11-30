-- Prove2me | Theorems.hex_50.hex_25.Thm_GlobalTheory_T_trdeg_compositum_le
-- name    : GlobalTheory.T.trdeg_compositum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:41.75312+00:00
-- url     : https://prove2.me/theorems/5025571f-69f4-5a5a-ab06-41885b2aab12
-- title:
--   T: trdeg compositum le
-- statement:
--   The T construction uses the trdeg compositum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegCompositumLeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegCompositumLeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_15.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLe
import Mathlib
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trdeg_compositum_le : ∀ (K₀ K₁ K₂ L : Type) [Field K₀] [Field K₁] [Field K₂] [Field L] [Algebra K₀ K₁] [Algebra K₀ K₂] [Algebra K₁ L] (φ : K₂ →+* L), φ.comp (algebraMap K₀ K₂) = (algebraMap K₁ L).comp (algebraMap K₀ K₁) → Subfield.closure (Set.range (algebraMap K₁ L) ∪ Set.range φ) = ⊤ → Algebra.trdeg K₁ L ≤ Algebra.trdeg K₀ K₂ := by sorry
