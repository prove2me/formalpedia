-- Prove2me | Theorems.hex_6d.hex_50.Thm_UnitaryProducts_Prose_unit_sample_corrector_ode
-- name    : UnitaryProducts.Prose.unit_sample_corrector_ode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:37.412615+00:00
-- url     : https://prove2.me/theorems/6d506d14-e712-5806-bbab-65e1638bf5a6
-- title:
--   Prose: unit sample corrector ode
-- statement:
--   Section 4.2: on the cell centered at the inclusive sample `j`, the
--   unit-step correction solves the stated equation with `Ω = H(j/T)` and
--   `D = H'(j/T)/T`, in the local variable `τ`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L159-L169
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L159-L169

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.unit_sample_corrector_ode {T : ℕ} (hT : 0 < T) (H Hd : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) {j : ℤ}
    (hj : 0 ≤ j ∧ j ≤ (T : ℤ)) (τ : ℝ) :
    let Y := PaperProof.allSampleCorrectorFamily T T H Hd hH j
    HasDerivAt Y
      (τ • ((1 / T : ℝ) • Hd ((j : ℝ) / T)) -
        I • (H ((j : ℝ) / T) * Y τ - Y τ * H ((j : ℝ) / T))) τ := by sorry
