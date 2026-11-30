-- Prove2me | Theorems.hex_8b.hex_b1.Thm_GlobalTheory_AlmostEt_cpow_mul_approx_pow_of_isSep
-- name    : GlobalTheory.AlmostEt.cpow_mul_approx_pow_of_isSep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:32:57.31498+00:00
-- url     : https://prove2.me/theorems/8bb1cb53-b2ee-58b6-a709-4c9d82f7a3de
-- title:
--   Almost Et: cpow mul approx pow of is Sep
-- statement:
--   The Almost Et construction uses the cpow mul approx pow of is Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowMulApproxPowOfAlmostEtaleSeparatingFamily.lean#L11-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowMulApproxPowOfAlmostEtaleSeparatingFamily.lean#L11-L95

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationFrobeniusSumSubLeNatCastPrimeStatement
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedPropertiesStatement
import Definitions.hex_e8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulApproxPowOfAlmostEtaleSeparatingFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.cpow_mul_approx_pow_of_isSep :
    ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ (N : Subgroup G) [Fintype (G ⧸ N)] (θ : ℝ≥0), θ ≤ 1 → (∀ u ∈ Fix L (⊤ : Subgroup G), ∃ w ∈ Fix L (⊤ : Subgroup G), v (u - w ^ p) ≤ θ * v u) → ∀ (n : ℕ) (a b : Fin n → L) (c : L), IsSep v N a b c → ∀ x ∈ Fix L N, v x ≤ 1 → ∃ w ∈ Fix L N, v (c ^ p * x - w ^ p) ≤ max θ (v (p : L)) := by sorry
