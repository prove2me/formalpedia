-- Prove2me | Theorems.hex_58.hex_b3.Thm_GlobalTheory_CurvInterp_HodgeGood_isHodgeFrame_of_eq
-- name    : GlobalTheory.CurvInterp.HodgeGood.isHodgeFrame_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:37.704321+00:00
-- url     : https://prove2.me/theorems/58b3a15e-85a8-562e-8e24-ad7a56a52020
-- title:
--   Hodge Good: is Hodge Frame of eq
-- statement:
--   The Hodge Good construction uses the is Hodge Frame of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalOfGoodEmbedding.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalOfGoodEmbedding.lean#L27-L39

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodChartHodgeMetricGenericFibreStatement
import Definitions.hex_e3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.HodgeGood
open Formalism.L2.Pj GlobalTheory.LieBase GlobalTheory.ShFam.Hor.ExpDirs ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.FrameNormLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.CurvInterp.HodgeGood.isHodgeFrame_of_eq {V V' : ∀ σ' : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ' r} (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hV : V σ = V' σ) {y : CxPts (genStr Z) σ} {f : EigFrame Z σ (y.1 ≫ genι Z)} (h : IsHodgeFrame V y f) :
    IsHodgeFrame V' y f := by sorry
