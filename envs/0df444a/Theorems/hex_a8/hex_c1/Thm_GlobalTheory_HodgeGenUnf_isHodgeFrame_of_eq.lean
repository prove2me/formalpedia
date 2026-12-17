-- Prove2me | Theorems.hex_a8.hex_c1.Thm_GlobalTheory_HodgeGenUnf_isHodgeFrame_of_eq
-- name    : GlobalTheory.HodgeGenUnf.isHodgeFrame_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:18.000488+00:00
-- url     : https://prove2.me/theorems/a8c18161-e81a-5999-819a-93d72fc54537
-- title:
--   Hodge Gen Unf: is Hodge Frame of eq
-- statement:
--   The Hodge Gen Unf construction uses the is Hodge Frame of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationComponentEqOfSameModulusPoint.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationComponentEqOfSameModulusPoint.lean#L85-L89

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_d0.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalFramesLieCoordinatesUnitaryStatement
import Definitions.hex_36.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentEqOfSameModulusPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieBase
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.FramePairGram GlobalTheory.TrueCx Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.HodgeOnDomain
open GlobalTheory GlobalTheory.HodgeGenUnf
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.HodgeGenUnf.isHodgeFrame_of_eq {Uf : ∀ σ' : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ' r} {U : Formalism.L2.PjFree.Unf Xo c σ r}
    (hq : Uf σ = U) (hσ : Formalism.L2.PjFree.GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom} (hx : IsOrth (U.X k) x.1) :
    IsHodgeFrame (Z := Z) Uf (cxPt Z (U.un k x)) (cxFrame Z (U.un k x)) := by sorry
