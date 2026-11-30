-- Prove2me | Theorems.hex_a6.hex_49.Thm_GlobalTheory_T_finite_etale_surjective_proj
-- name    : GlobalTheory.T.finite_etale_surjective_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:23:35.556851+00:00
-- url     : https://prove2.me/theorems/a6493227-0acd-4731-9283-fc37d9e64e7c
-- title:
--   T: finite etale surjective proj
-- statement:
--   The T construction uses the finite etale surjective proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProjStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProjStatement.lean#L8-L9

import Mathlib
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_a1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_etale_surjective_proj : ∀ (n : ℕ), n ≠ 0 → ∀ (V : Scheme.{0}), IsFinite (proj n V) ∧ Etale (proj n V) ∧ Surjective (proj n V) := by sorry
