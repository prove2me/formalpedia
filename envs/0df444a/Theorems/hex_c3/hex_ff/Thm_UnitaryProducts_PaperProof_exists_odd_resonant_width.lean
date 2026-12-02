-- Prove2me | Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_exists_odd_resonant_width
-- name    : UnitaryProducts.PaperProof.exists_odd_resonant_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:29.801363+00:00
-- url     : https://prove2.me/theorems/c3ff1ecb-362f-50b7-bcae-e34d0f559be0
-- title:
--   Paper Proof: exists odd resonant width
-- statement:
--   The odd-over-odd density statement supplies the unrestricted odd-resonance
--   form used by the continuity argument.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L59-L63
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L59-L63

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.exists_odd_resonant_width {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (ω : ℝ) (T m : ℕ), a < ω ∧ ω < b ∧ 0 < T ∧
      (T : ℝ) * ω = (2 * m + 1) * π := by sorry
