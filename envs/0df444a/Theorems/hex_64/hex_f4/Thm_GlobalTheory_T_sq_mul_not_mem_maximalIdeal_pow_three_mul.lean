-- Prove2me | Theorems.hex_64.hex_f4.Thm_GlobalTheory_T_sq_mul_not_mem_maximalIdeal_pow_three_mul
-- name    : GlobalTheory.T.sq_mul_not_mem_maximalIdeal_pow_three_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:36.830574+00:00
-- url     : https://prove2.me/theorems/64f48381-0594-5af0-8926-2e7a486e5057
-- title:
--   T: sq mul not mem maximal Ideal pow three mul
-- statement:
--   The T construction uses the sq mul not mem maximal Ideal pow three mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqMulNotMemMaximalIdealPowThreeMulStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqMulNotMemMaximalIdealPowThreeMulStatement.lean#L6-L7

import Mathlib
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqMulNotMemMaximalIdealPowThreeMul
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqMulNotMemMaximalIdealPowThreeMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sq_mul_not_mem_maximalIdeal_pow_three_mul : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p e : ℕ) (c : ℤ), p.Prime → 0 < e → OrdIs F p e → ¬ (p : ℤ) ∣ c → ∀ w ∈ 𝓂[F] ^ (3 * e), ((w : 𝒪[F]) : F) ≠ (p : F) ^ 2 * (c : F) := by sorry
