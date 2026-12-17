-- Prove2me | Theorems.hex_ba.hex_61.Thm_GlobalTheory_ShFam_ExpCoord_base_eq
-- name    : GlobalTheory.ShFam.ExpCoord.base_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:30:40.209611+00:00
-- url     : https://prove2.me/theorems/ba61ae19-9de2-59f5-8c6a-3522960411a1
-- title:
--   Exp Coord: base eq
-- statement:
--   The Exp Coord construction uses the base eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFamilyChartHolomorphic.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFamilyChartHolomorphic.lean#L27-L35

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_43.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFrames
import Definitions.hex_39.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExponentialModelFiberOfUniformisationExp
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedComplexPointOfEigenFrameOffBoundaryStatement
import Definitions.hex_06.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordinatesTangentFieldHolomorphicPeriodMapStatement
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFamilyChartHolomorphic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_FamSpan_base_eq
import Theorems.hex_7f.hex_48.Thm_GlobalTheory_GroupGlue_base_eq
import Theorems.hex_bf.hex_16.Thm_GlobalTheory_PhiPull_base_eq
import Theorems.hex_34.hex_39.Thm_GlobalTheory_TrueCx_TorFrHolo_isDerivAt0_of_cart
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_TrueCx_TorFrHolo_isHolTo_lift
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_e9.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_base_eq
import Theorems.hex_76.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_hom
import Theorems.hex_05.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ArcQ
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ExpCoord
open ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows (isDerivAt0_comp_hom isDerivAt0_unique)
open GlobalTheory.TrueCx.TorFrHolo (isDerivAt0_of_cart isHolTo_lift)
open GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β) {σ : c.F →+* ℂ}

theorem GlobalTheory.ShFam.ExpCoord.base_eq [Mono (genι Z)] (q : FrPt Xo c (CAt σ)) {w : Sp (DualNumber ℂ) ⟶ Z.oF.t.G.left}
    {v : Sp (DualNumber ℂ) ⟶ Z.t.G.left} (hv : IsTanAtG Z.t ((cxPt Z q).1 ≫ genι Z) v) (hw : w ≫ Z.m.φ = v) :
    w ≫ Z.oF.t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ GlobalTheory.AllWt.ptF (S := CAt σ) q := by sorry
