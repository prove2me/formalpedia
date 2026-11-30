-- Prove2me | Theorems.hex_98.hex_ef.Thm_GlobalTheory_T_root_decompose_orthogonal
-- name    : GlobalTheory.T.root_decompose_orthogonal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:21.537746+00:00
-- url     : https://prove2.me/theorems/98ef3b13-f9f7-4518-bd67-cefdc348cba3
-- title:
--   T: root decompose orthogonal
-- statement:
--   The T construction uses the root decompose orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootDecomposeOrthogonalStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootDecomposeOrthogonalStatement.lean#L7-L9

import Mathlib
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonal
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.root_decompose_orthogonal : ∀ {k : ℕ} {T : Finset (SV k)} {u v : SV k}, IsPar T → u ∈ T → v ∈ T → v ≠ u →
  ∃ κ : ℝ, 0 < κ ∧ ∃ t : ℝ, rt T v = κ • rt (T.erase u) v + t • rt T u ∧ ⟪rt (T.erase u) v, rt T u⟫_ℝ = 0 := by sorry
