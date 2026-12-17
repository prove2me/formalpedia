-- Prove2me | Theorems.hex_bf.hex_84.Thm_GlobalTheory_PairCovRat_exists_coord_form
-- name    : GlobalTheory.PairCovRat.exists_coord_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:20.962819+00:00
-- url     : https://prove2.me/theorems/bf841279-c725-5951-949c-722a72d934ea
-- title:
--   Pair Cov Rat: exists coord form
-- statement:
--   The Pair Cov Rat construction uses the exists coord form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeComparison.lean#L84-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeComparison.lean#L84-L99

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleGenericFibreData
import Definitions.hex_66.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRootTransitionFactors
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSectionLiftsLocally
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_10.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeComparison
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovRat
open GlobalTheory.FlagCovDivCore
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.LieMet MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}

theorem GlobalTheory.PairCovRat.exists_coord_form {K : Type} [CommRing K] {χ : c.F →+* K} {x : Sp K ⟶ Z.X} (g : EigFrame Z χ x)
    (τ : E →+* ℂ) {m : ℕ} {uu : Fin m → (Sp (DualNumber K) ⟶ Z.t.G.left)} (hu : ∀ b, IsEigTan Z χ x τ (uu b))
    (k : Fin (Dw.mult τ)) : ∃ d : Fin m → K, ∀ (a : Fin m → K) (w : Sp (DualNumber K) ⟶ Z.t.G.left)
      (cf : Fin (Dw.mult τ) → K), IsCombAtG Z.t x uu a w → IsCombAtG Z.t x (g.v τ) cf w → cf k = ∑ b, a b * d b := by sorry
