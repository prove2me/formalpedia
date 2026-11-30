-- Prove2me | Theorems.hex_a8.hex_30.Thm_GlobalTheory_exists_reduced_basis_unique_min_of_le
-- name    : GlobalTheory.exists_reduced_basis_unique_min_of_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T12:26:02.403458+00:00
-- url     : https://prove2.me/theorems/a830b814-d23c-40a6-b66e-85e1ac8035e1
-- title:
--   Global Theory: exists reduced basis unique min of le
-- statement:
--   The Global Theory construction uses the exists reduced basis unique min of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReducedBasisOfLinearIndependent.lean#L227-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReducedBasisOfLinearIndependent.lean#L227-L246

import Mathlib
import Definitions.hex_d9.hex_da.Def_ReciprocityTheory_ReducedBases_ExistsRedOf
import Definitions.hex_a4.hex_6f.Def_ReciprocityTheory_ReducedBases_PrefixProdGeOne
import Definitions.hex_d4.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_IntegralModuleBases_NormGsoSqLeTwoPowMulOfValEqAdd
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReducedBasisOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module Matrix
open scoped InnerProductSpace TensorProduct MatrixOrder ComplexOrder
open GlobalTheory
open ReciprocityTheory.ReducedBases ReciprocityTheory.ReducedBases.T2 ReciprocityTheory.ChartRestriction.G.AR.IntegralModuleBases
variable {X : Type*} [AddCommGroup X] {d : ℕ}

theorem GlobalTheory.exists_reduced_basis_unique_min_of_le [Module.Free ℤ X] [Module.Finite ℤ X]
    (hd : finrank ℤ X = d) {g : ℕ} (hg : d ≤ g) (q : QuadraticMap ℤ X ℝ)
    (hq : (realExt q).PosDef) :
    ∃ e : Basis (Fin d) ℤ X,
      (∀ (i : Fin d) (μ : X), |QuadraticMap.polar q (e i) μ| ≤
        (g : ℝ) * (2 : ℝ) ^ ((g : ℝ) / 2) * QuadraticMap.polar q μ μ) ∧
      (∀ N : ℤ, 1 ≤ N → ∀ α : X, (∀ w : X, q α ≤ q (α + N • w)) → ∀ i : Fin d,
        |(e.repr α i : ℝ)| ≤ (g : ℝ) * (3 / 2 : ℝ) ^ g * (2 : ℝ) ^ ((g : ℝ) / 2 - 1) * N) ∧
      ∀ N : ℤ, 2 * ((g : ℝ) * (2 : ℝ) ^ ((g : ℝ) / 2)) < N → ∀ (i : Fin d) (w : X), w ≠ 0 →
        q (e i) < q (e i + N • w) ∧ q (-e i) < q (-e i + N • w) := by sorry
