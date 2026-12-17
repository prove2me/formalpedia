-- Prove2me | Theorems.hex_d5.hex_90.Thm_GlobalTheory_ExpChartMetric_sq_norm_dir_le
-- name    : GlobalTheory.ExpChartMetric.sq_norm_dir_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:19:58.423861+00:00
-- url     : https://prove2.me/theorems/d59025ac-9df3-5474-8b58-305ea7c6f816
-- title:
--   Exp Chart Metric: sq norm dir le
-- statement:
--   The Exp Chart Metric construction uses the sq norm dir le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialChartDerivativeBound.lean#L77-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialChartDerivativeBound.lean#L77-L98

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocal
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_28.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartDerivativeBound
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpChartMetric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  [SmoothOfRelativeDimension Dw.dim (genStr Z)] {σ : c.F →+* ℂ} {g : ℕ}

theorem GlobalTheory.ExpChartMetric.sq_norm_dir_le (x : OddPrimesWithRootsOfUnity Z) {y : CxPts (genStr Z) σ} (ε : (Fin g → ℂ) → (Sp ℂ ⟶ Z.t.G.left))
    (e0 : ε 0 = (1 : Over.mk (y.1 ≫ genι Z) ⟶ Z.t.G).left)
    (huniq : ∀ v, IsTanAtG Z.t (y.1 ≫ genι Z) v → ∃! w, IsDerivAt0 ε w v) (f : EigFrame Z σ (y.1 ≫ genι Z))
    (W : Pad.Letter Dw → Fin g → ℂ) (hW : ∀ z : Pad.Letter Dw, IsDerivAt0 ε (W z) (f.v z.1 z.2)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (τ : E →+* ℂ) (u : Fin (Dw.mult τ) → ℂ), ‖∑ b, u b • W ⟨τ, b⟩‖ ^ 2 ≤ C * (star u ⬝ᵥ x.gram y f τ *ᵥ u).re)
    (v : TanM (y.1 ≫ genι Z) Z.t.G) (w : Fin g → ℂ) (hw : IsDerivAt0 ε w (tv v).left) :
    ‖w‖ ^ 2 ≤ (Fintype.card (E →+* ℂ) : ℝ) * C * (x.met σ y v v).re := by sorry
