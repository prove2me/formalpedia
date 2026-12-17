-- Prove2me | Theorems.hex_c9.hex_d6.Thm_GlobalTheory_FlagCls_exists_eigFrame_of_bases
-- name    : GlobalTheory.FlagCls.exists_eigFrame_of_bases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:26:35.62049+00:00
-- url     : https://prove2.me/theorems/c9d669db-7699-53ee-a327-00f5d1673ee0
-- title:
--   Flag Cls: exists eig Frame of bases
-- statement:
--   The Flag Cls construction uses the exists eig Frame of bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagBundleFamily.lean#L66-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagBundleFamily.lean#L66-L83

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_99.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangularStatement
import Definitions.hex_e8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleRankDualStatement
import Definitions.hex_f1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamily
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
open ReciprocityTheory.ChartRestriction.G.PullbackSections
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}

theorem GlobalTheory.FlagCls.exists_eigFrame_of_bases {K : Type} [CommRing K] {φ : c.F →+* K} {x : Sp K ⟶ Z.X} {ι : Type} {rk : ι → ℕ}
    {emb : ι → (E →+* ℂ)} (hr : ∀ a, rk a = Dw.mult (emb a)) (hb : Function.Bijective emb)
    {v : ∀ a, Fin (rk a) → (Sp (DualNumber K) ⟶ Z.t.G.left)} (hv : ∀ a, IsEigBasis Z φ x (emb a) (v a)) :
    ∃ g : EigFrame Z φ x, ∀ a, (fun i => g.v (emb a) (Fin.cast (hr a) i)) = v a := by sorry
