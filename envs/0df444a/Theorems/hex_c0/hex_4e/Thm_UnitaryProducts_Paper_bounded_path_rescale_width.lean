-- Prove2me | Theorems.hex_c0.hex_4e.Thm_UnitaryProducts_Paper_bounded_path_rescale_width
-- name    : UnitaryProducts.Paper.bounded_path_rescale_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:54:24.621262+00:00
-- url     : https://prove2.me/theorems/c04e8630-a215-5aba-81d9-6fbc0f3ec3ba
-- title:
--   Paper: bounded path rescale width
-- statement:
--   The abstract and Section 1, energy/time rescaling: a uniform operator-norm bound supplies
--   width at most pi at every sample, including the endpoint, after rescaling to sufficiently many
--   unit steps. The endpoint evolution is
--   unchanged. The sufficient step count is max(2, ceil(2TB/pi)), linear in duration and energy.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L92-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L92-L130

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.bounded_path_rescale_width [NeZero d] {H U : ℝ → 𝕄} {T B : ℝ}
    (hT : 0 < T) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ B)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ max 2 (2 * T * B / π + 1) ∧
      IsEvolution (fun t ↦ (T / N) • H (t / N))
        (fun t ↦ U ((T / N) * t)) 0 N ∧ U ((T / N) * N) = U T ∧
      ∀ j : ℕ, ∀ hj : j ≤ N, ∀ p q,
        (T / N) * |(hH _ (unit_sample_mem_le hj)).eigenvalues p -
          (hH _ (unit_sample_mem_le hj)).eigenvalues q| ≤ π := by sorry
