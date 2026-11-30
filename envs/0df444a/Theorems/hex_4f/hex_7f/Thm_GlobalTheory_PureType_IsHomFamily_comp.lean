-- Prove2me | Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
-- name    : GlobalTheory.PureType.IsHomFamily.comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:33:39.226055+00:00
-- url     : https://prove2.me/theorems/4f7fbd8c-b72f-5c2b-8233-c6abd5cab325
-- title:
--   Is Hom Family: comp
-- statement:
--   The Is Hom Family construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsIsHomFamilyComplex.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsIsHomFamilyComplex.lean#L80-L95

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_5a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomOfLinearScalingHermForm
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Definitions.hex_55.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreThetaStatement
import Definitions.hex_de.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PureTypeVectorSpansQuadraticLattice
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.PureType.IsHomFamily.comp {D : Datum H} {R : Type} [CommRing R] {t : SAB H (Sp R)} {B B' : Over (Sp R)} [GrpObj B]
    [GrpObj B'] {M : LB B.left} {M' : LB B'.left} (hM : M.IsLB) (hM' : M'.IsLB) (e : B' ⟶ B) [IsMonHom e]
    (he : LBIso M' (M.pull e.left)) {v : epsR R ⟶ B'} {L : Submodule (𝓞 E) D.La} {ρ : R} {S : Set L}
    {φ : L → (B ⟶ t.G)} (h : IsHomFamily t B M (v ≫ e) L ρ S φ) :
    IsHomFamily t B' M' v L ρ S (fun a => e ≫ φ a) := by sorry
