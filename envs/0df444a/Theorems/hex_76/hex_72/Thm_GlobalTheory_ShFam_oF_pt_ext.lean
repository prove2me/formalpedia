-- Prove2me | Theorems.hex_76.hex_72.Thm_GlobalTheory_ShFam_oF_pt_ext
-- name    : GlobalTheory.ShFam.oF_pt_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:00:48.866586+00:00
-- url     : https://prove2.me/theorems/76726d7b-6d0f-58c3-97b3-4839469fcece
-- title:
--   Sh Fam: o F pt ext
-- statement:
--   The Sh Fam construction uses the o F pt ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RiemannFormFramePoint.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RiemannFormFramePoint.lean#L17-L36

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_e5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannFormFramePoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.ShFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ShFam.oF_pt_ext {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)} {R : Type} [CommRing R] {w w' : Sp R ⟶ Z.oF.t.G.left}
    (h0 : w ≫ Z.m0.toSABMap.φ = w' ≫ Z.m0.toSABMap.φ) (h : w ≫ Z.m.φ ≫ Z.t.G.hom = w' ≫ Z.m.φ ≫ Z.t.G.hom) : w = w' := by sorry
