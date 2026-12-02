-- Prove2me | Theorems.hex_8d.hex_08.Thm_UnitaryProducts_PaperProof_introthm_unit
-- name    : UnitaryProducts.PaperProof.introthm_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:01.312148+00:00
-- url     : https://prove2.me/theorems/8d084331-3e14-51e9-a377-101f4c227d7d
-- title:
--   Paper Proof: introthm unit
-- statement:
--   **Theorem A** (`introthm:unit`): for every integer `T ≥ 1`, the
--   width-pi comparison with the derivative supremum and its Lipschitz constant `L`.
--   The proof specializes (4.6), bounds both endpoint derivatives by their supremum,
--   and inserts the three decimal upper bounds. Dimension zero is included.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntroTheorems.lean#L36-L68
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntroTheorems.lean#L36-L68

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_3c.hex_be.Def_UnitaryProducts_PaperProof_IntroTheorems
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Real
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.introthm_unit
    (H : ℝ → 𝕄) (T : ℕ) (hT : 1 ≤ T) (hH : IsTimeDepHamiltonian H)
    (L : ℝ) (hder : HasLipschitzDerivative H (derivWithin H (Icc (0 : ℝ) 1)) L)
    (hwidth : HasSampleWidth H T π) :
    let D := unitSupNorm (derivWithin H (Icc (0 : ℝ) 1))
    ‖UnitaryProducts.evol (H 1) (1 / 2) * (unitProduct H T).1 *
      UnitaryProducts.evol (H 0) (-(1 / 2)) - evolution H T T‖ ≤
      ((116 / 1000 : ℝ) * D + (143 / 1000 : ℝ) * L + (61 / 1000 : ℝ) * D ^ 2) / T := by sorry
