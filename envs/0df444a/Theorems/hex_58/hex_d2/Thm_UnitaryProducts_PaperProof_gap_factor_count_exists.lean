-- Prove2me | Theorems.hex_58.hex_d2.Thm_UnitaryProducts_PaperProof_gap_factor_count_exists
-- name    : UnitaryProducts.PaperProof.gap_factor_count_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:08.782994+00:00
-- url     : https://prove2.me/theorems/58d2fd98-95f3-5020-9ce1-7a58b0e58b19
-- title:
--   Paper Proof: gap factor count exists
-- statement:
--   An integer number of unit-time factors realizes the inverse-gap accuracy
--   count. For `ε Γstar ≤ 1`, the count is at most `(K+2)/(ε Γstar)`, an explicit
--   uniform form of the `O(1/(ε Γstar))` assertion after Example 5.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L884-L908
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L884-L908

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_factor_count_exists {error : ℕ → ℝ} {K ε g : ℝ}
    (hK : 0 ≤ K) (hε : 0 < ε) (hg : 0 < g) (hsmall : ε * g ≤ 1)
    (herror : ∀ T : ℕ, 0 < T → error T ≤ K / ((T : ℝ) * g)) :
    ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ (K + 2) / (ε * g) ∧ error T ≤ ε := by sorry
