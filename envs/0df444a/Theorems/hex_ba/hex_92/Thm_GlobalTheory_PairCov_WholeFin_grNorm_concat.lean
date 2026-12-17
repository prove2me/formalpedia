-- Prove2me | Theorems.hex_ba.hex_92.Thm_GlobalTheory_PairCov_WholeFin_grNorm_concat
-- name    : GlobalTheory.PairCov.WholeFin.grNorm_concat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:54:56.569585+00:00
-- url     : https://prove2.me/theorems/ba925ba8-e63b-5e1d-a742-e43be8c058d2
-- title:
--   Whole Fin: gr Norm concat
-- statement:
--   The Whole Fin construction uses the gr Norm concat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeHeight.lean#L179-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeHeight.lean#L179-L259

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrNormOfTri
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeHeight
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCov GlobalTheory.PairCov.WholeFin
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.BcRead.FinPl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.PullbackSections MonoidalCategory CartesianMonoidalCategory MonObj

theorem GlobalTheory.PairCov.WholeFin.grNorm_concat {C : Type} [NontriviallyNormedField C] {φ : c.F →+* C} {x : Sp C ⟶ Z.X}
    (Λ : Set (Sp (DualNumber C) ⟶ Z.t.G.left))
    {u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber C) ⟶ Z.t.G.left)} (hu : ∀ τ, IsEigBasis Z φ x τ (u τ))
    {σ : E →+* ℂ} {i : Fin (Dw.mult σ)} (k : Fin (letters Dw).length) (hk : (letters Dw).get k = ⟨σ, i⟩) :
    grNorm Z.t x Λ (fun a => u ((letters Dw).get a).1 ((letters Dw).get a).2) k =
      grNorm Z.t x {w | InGr Z φ x Λ σ w} (u σ) i := by sorry
