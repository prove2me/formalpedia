-- Prove2me | Theorems.hex_bc.hex_f7.Thm_GlobalTheory_FlagCptRad_isHom_apply_eq
-- name    : GlobalTheory.FlagCptRad.isHom_apply_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:58:38.856525+00:00
-- url     : https://prove2.me/theorems/bcf7a71f-8d7d-592c-bd92-dbe5e974b8bc
-- title:
--   Flag Cpt Rad: is Hom apply eq
-- statement:
--   The Flag Cpt Rad construction uses the is Hom apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RadicalPrincipalIdealsStayRadicalFlagComponent.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RadicalPrincipalIdealsStayRadicalFlagComponent.lean#L12-L23

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModel
import Definitions.hex_f0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagRefinementBundleComp
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenFrameBasePointLiftsUniqueFlagSpace
import Definitions.hex_98.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZeroStatement
import Definitions.hex_57.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentClassifyingMapBijectiveGeomPoiStatement
import Definitions.hex_e8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RadicalPrincipalIdealsStayRadicalFlagComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.FlagCptRad

theorem GlobalTheory.FlagCptRad.isHom_apply_eq {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
    {M : GlobalTheory.ZH.RatModel F Ω} {M' : GlobalTheory.ZH.RatModel F Ω'} {φ ψ : Ω →ₐ[F] Ω'} {f : M'.Z ⟶ M.Z}
    (hφ : M.IsHom M' φ f) (hψ : M.IsHom M' ψ f) (x : Ω) : φ x = ψ x := by sorry
