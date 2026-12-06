-- Prove2me | Theorems.hex_bc.hex_58.Thm_GlobalTheory_T_conj_blockLower_mem_principalSeriesCongruence
-- name    : GlobalTheory.T.conj_blockLower_mem_principalSeriesCongruence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:07:49.806367+00:00
-- url     : https://prove2.me/theorems/bc585490-154c-56a6-94c6-fe09f723ad73
-- title:
--   T: conj block Lower mem principal Series Congruence
-- statement:
--   The T construction uses the conj block Lower mem principal Series Congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjBlockLowerMemPrincipalSeriesCongruenceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjBlockLowerMemPrincipalSeriesCongruenceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjBlockLowerMemPrincipalSeriesCongruence
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjBlockLowerMemPrincipalSeriesCongruenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_blockLower_mem_principalSeriesCongruence : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (r : ℕ) (ϖ : k), ϖ ≠ 0 → valuation k ϖ < 1 → ∀ (z : GL (Fin n) k), z.val = Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r then ϖ else 1) → ∀ g ∈ grp ψ, (∀ a b : Fin n, (a : ℕ) < r → r ≤ (b : ℕ) → g.val a b = 0) → z⁻¹ * g * z ∈ grp ψ ∧ theta ψ (z⁻¹ * g * z) = theta ψ g := by sorry
