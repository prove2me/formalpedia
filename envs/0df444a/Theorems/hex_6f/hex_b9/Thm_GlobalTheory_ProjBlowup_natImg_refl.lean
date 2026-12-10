-- Prove2me | Theorems.hex_6f.hex_b9.Thm_GlobalTheory_ProjBlowup_natImg_refl
-- name    : GlobalTheory.ProjBlowup.natImg_refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:23:50.601325+00:00
-- url     : https://prove2.me/theorems/6fb91001-bfd2-5ed7-8500-339f07d357ae
-- title:
--   Proj Blowup: nat Img refl
-- statement:
--   The Proj Blowup construction uses the nat Img refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionOfIsIsoRestrict.lean#L173-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionOfIsIsoRestrict.lean#L173-L192

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_a9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHomStatement
import Definitions.hex_aa.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPullbackOfNormalFlatProjStatement
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsGenerateIdealProjectiveStatement
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsGenerateIdealAlongComapOfTwistedStatement
import Definitions.hex_55.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSchemeTheoreticallyDominantComplEffCartierStatement
import Definitions.hex_d1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjMapProportionalSectionsStatement
import Definitions.hex_0c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfProportionalToGeneratingSectionsStatement
import Definitions.hex_a7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EffCartierOfProportionalSectionsStatement
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.ProjBlowup
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ProjBlowup.natImg_refl (Z : Mdl Y i₀) {k : Type} [Field k] (w : Sp k ⟶ Z.X) (hw : Set.range w ⊆ Z.opn) :
    NatImg Z Z w w := by sorry
