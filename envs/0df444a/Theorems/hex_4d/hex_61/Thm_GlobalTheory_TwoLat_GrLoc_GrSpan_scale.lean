-- Prove2me | Theorems.hex_4d.hex_61.Thm_GlobalTheory_TwoLat_GrLoc_GrSpan_scale
-- name    : GlobalTheory.TwoLat.GrLoc.GrSpan.scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:54:21.292557+00:00
-- url     : https://prove2.me/theorems/4d6185cd-a563-5342-badd-db1e87554e65
-- title:
--   Gr Span: scale
-- statement:
--   The Gr Span construction uses the scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelFiniteCoverNormal.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelFiniteCoverNormal.lean#L101-L110

import Mathlib
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrBasis
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocGrLat
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_83.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFirst
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
import Definitions.hex_91.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelFiniteCoverNormal
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_CompHt_LieTie_scale
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale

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
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.GrLoc
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)

theorem GlobalTheory.TwoLat.GrLoc.GrSpan.scale {p : ℕ} [Fact p.Prime] {φ : c.F →+* ℂ_[p]} {y : Sp ℂ_[p] ⟶ Z.X} {τ : E →+* ℂ} {r : ℕ}
    {u : Fin r → (Sp (DualNumber ℂ_[p]) ⟶ Z.t.G.left)} {N : ℕ} (hu : IsUnit (N : ℂ_[p]))
    (ht : ∀ i, IsTanAtG Z.t y (u i)) (h : GrSpan Z p φ y τ u fun a => ‖(N : ℂ_[p]) * a‖ ≤ 1) :
    GrSpan Z p φ y τ (fun i => spMap (epsMul (Ring.inverse (N : ℂ_[p]))) ≫ u i) fun a => ‖a‖ ≤ 1 := by sorry
