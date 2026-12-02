-- Prove2me | Theorems.hex_b3.hex_ad.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivAt_periodic_corrector
-- name    : UnitaryProducts.Paper.UnitStepsProse.hasDerivAt_periodic_corrector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:32.125785+00:00
-- url     : https://prove2.me/theorems/b3addce0-5e5a-55ea-9827-692f114b15ba
-- title:
--   Unit Steps Prose: has Deriv At periodic corrector
-- statement:
--   Section 4.1 after the canonical-cell construction in Lemma A.1: the periodic corrector
--   satisfies its equation at every real
--   local time in the release's variation-of-constants extension.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L201-L211
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L201-L211

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.Paper.UnitStepsProse.hasDerivAt_periodic_corrector (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄) (t : ℝ) :
    HasDerivAt (periodicCorrectorData Ω hΩ D).2.2
      (t • D - I • (Ω * (periodicCorrectorData Ω hΩ D).2.2 t -
        (periodicCorrectorData Ω hΩ D).2.2 t * Ω)) t := by sorry
