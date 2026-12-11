-- Prove2me | Theorems.hex_5e.hex_b3.Thm_GlobalTheory_Poinc_SumSq_exists_smul_eq_sum_vecMulVec_span
-- name    : GlobalTheory.Poinc.SumSq.exists_smul_eq_sum_vecMulVec_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:16:49.834829+00:00
-- url     : https://prove2.me/theorems/5eb3e0c1-43e3-5d7b-97d1-2c15eaecbe28
-- title:
--   Sum Sq: exists smul eq sum vec Mul Vec span
-- statement:
--   The Sum Sq construction uses the exists smul eq sum vec Mul Vec span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulEqSumVecMulVecSpanningFamily.lean#L143-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulEqSumVecMulVecSpanningFamily.lean#L143-L190

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulEqSumVecMulVecSpanningFamily
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SumSq

theorem GlobalTheory.Poinc.SumSq.exists_smul_eq_sum_vecMulVec_span :
    ∀ (r : ℕ) (L : Matrix (Fin r) (Fin r) ℤ), (L.map (Int.cast : ℤ → ℝ)).PosDef →
      ∃ (D m : ℕ) (a : Fin m → Fin r → ℤ), 1 ≤ D ∧ Submodule.span ℤ (Set.range a) = ⊤ ∧
        (D : ℤ) • L = ∑ i, Matrix.vecMulVec (a i) (a i) := by sorry
