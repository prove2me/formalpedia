-- Prove2me | Theorems.hex_7f.hex_ea.Thm_UnitaryProducts_PaperProof_odd_resonant_runtimes
-- name    : UnitaryProducts.PaperProof.odd_resonant_runtimes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:30.379197+00:00
-- url     : https://prove2.me/theorems/7fea9b27-268a-524e-a5ca-bf4f673f4536
-- title:
--   Paper Proof: odd resonant runtimes
-- statement:
--   Every odd multiple of a resonant denominator is resonant, and these
--   integer runtimes tend to infinity. This is the first limiting sequence in the
--   all-width optimality paragraph after Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L68-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L68-L88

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

theorem UnitaryProducts.PaperProof.odd_resonant_runtimes {ω : ℝ} {q m : ℕ} (hq : 0 < q)
    (hres : (q : ℝ) * ω = (2 * m + 1) * π) :
    (∀ k : ℕ, 0 < q * (2 * k + 1) ∧
      ((q * (2 * k + 1) : ℕ) : ℝ) * ω =
        (2 * ((2 * m * k + m + k : ℕ) : ℝ) + 1) * π) ∧
    Tendsto (fun k : ℕ ↦ q * (2 * k + 1)) atTop atTop := by sorry
