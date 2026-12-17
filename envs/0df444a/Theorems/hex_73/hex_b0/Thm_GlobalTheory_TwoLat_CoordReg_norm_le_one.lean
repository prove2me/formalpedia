-- Prove2me | Theorems.hex_73.hex_b0.Thm_GlobalTheory_TwoLat_CoordReg_norm_le_one
-- name    : GlobalTheory.TwoLat.CoordReg.norm_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:57:46.045746+00:00
-- url     : https://prove2.me/theorems/73b07792-1d5d-596b-bb97-11f5af83d276
-- title:
--   Coord Reg: norm le one
-- statement:
--   The Coord Reg construction uses the norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelBaseChangeNormal.lean#L48-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelBaseChangeNormal.lean#L48-L66

import Mathlib
import Definitions.hex_da.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordMat
import Definitions.hex_83.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFirst
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityCriterionNormalModel
import Definitions.hex_85.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelBaseChangeNormal
import Theorems.hex_c6.hex_3e.Thm_GlobalTheory_ArLieBase_Trans_norm_le_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.CoordReg
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)

theorem GlobalTheory.TwoLat.CoordReg.norm_le_one {C : Type} [NormedField C] {φ : c.F →+* C} {x : Sp C ⟶ Z.X} {τ : E →+* ℂ} {r : ℕ}
    {u u' : Fin r → (Sp (DualNumber C) ⟶ Z.t.G.left)} (hu : IsEigBasis Z φ x τ u) (hu' : IsEigBasis Z φ x τ u')
    {Λ : Set (Sp (DualNumber C) ⟶ Z.t.G.left)} {δ : C} (hδ : ‖δ‖ = 1)
    (h : ∀ w, IsEigTan Z φ x τ w →
      ((∃ a : Fin r → C, (∀ i, ‖a i‖ ≤ 1) ∧ IsCombAtG Z.t x u a w) ↔ InGr Z φ x Λ τ w))
    (h' : ∀ w, IsEigTan Z φ x τ w →
      ((∃ a : Fin r → C, (∀ i, ‖a i‖ ≤ 1) ∧ IsCombAtG Z.t x u' a w) ↔ spMap (epsMul δ) ≫ w ∈ Λ))
    {i : Fin r} {a : Fin r → C} (ha : IsCombAtG Z.t x u a (u' i)) (b : Fin r) : ‖a b‖ ≤ 1 := by sorry
