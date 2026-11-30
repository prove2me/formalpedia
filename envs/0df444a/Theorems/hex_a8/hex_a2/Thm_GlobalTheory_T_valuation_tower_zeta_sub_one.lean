-- Prove2me | Theorems.hex_a8.hex_a2.Thm_GlobalTheory_T_valuation_tower_zeta_sub_one
-- name    : GlobalTheory.T.valuation_tower_zeta_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:39:21.447891+00:00
-- url     : https://prove2.me/theorems/a8a239a4-8f97-5dd4-9be6-ea0d409903df
-- title:
--   T: valuation tower zeta sub one
-- statement:
--   The T construction uses the valuation tower zeta sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationTowerZetaSubOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationTowerZetaSubOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationTowerZetaSubOne
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationTowerZetaSubOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_tower_zeta_sub_one : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], p ≠ 2 → ∀ (T : Tower p Ω) (v : Valuation Ω ℝ≥0), v (p : Ω) < 1 → ∀ n : ℕ, 1 ≤ n → v (T.ζ n - 1) < 1 ∧ v (p : Ω) ≤ v (T.ζ 1 - 1) * v (T.ζ n - 1) := by sorry
