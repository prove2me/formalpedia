-- Prove2me | Theorems.hex_63.hex_a6.Thm_GlobalTheory_Harm_HighestUnique_notMem_vars
-- name    : GlobalTheory.Harm.HighestUnique.notMem_vars
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:58:09.211528+00:00
-- url     : https://prove2.me/theorems/63a63372-0dd8-4cb9-a781-e7085d342004
-- title:
--   Highest Unique: not Mem vars
-- statement:
--   The Highest Unique construction uses the not Mem vars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsEqMulProdMinors.lean#L187-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsEqMulProdMinors.lean#L187-L246

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}
variable [DecidableEq σ] (h : p + q ≤ n) (z : Fin p × Fin n → σ) (hz : Function.Injective z)
  (y : Fin q × Fin n → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
  {P : MvPolynomial σ K} (a : Fin p → ℕ) (b : Fin q → ℕ) (ha : Antitone a) (hb : Antitone b)
  (hrz : ∀ i, ∀ m ∈ P.support, ∑ k, m (z (i, k)) = a i)
  (hry : ∀ i, ∀ m ∈ P.support, ∑ k, m (y (i, k)) = b i)
  (hiz : ∀ i j : Fin p, i < j → ∀ t : K,
    bind₁ (fun s => X s + ∑ k, if s = z (j, k) then C t * X (z (i, k)) else 0) P = P)
  (hiy : ∀ i j : Fin q, i < j → ∀ t : K,
    bind₁ (fun s => X s + ∑ k, if s = y (j, k) then C t * X (y (i, k)) else 0) P = P)
  (hharm : ∀ i j, ∑ l, pderiv (z (i, l)) (pderiv (y (j, l)) P) = 0)
  (κ : Fin n → ℤ) (hκ : Antitone κ)
  (hup : ∀ k l, k < l → mixedOp K z y k l P = 0)
  (hwt : ∀ k, mixedOp K z y k k P = (κ k : K) • P)
include h hz hy hzy ha hb hrz hry hiz hiy hharm hκ hup hwt

theorem GlobalTheory.Harm.HighestUnique.notMem_vars : (∀ i (k : Fin n), p ≤ k → z (i, k) ∉ P.vars) ∧
    ∀ j (k : Fin n), (k : ℕ) < n - q → y (j, k) ∉ P.vars := by sorry
