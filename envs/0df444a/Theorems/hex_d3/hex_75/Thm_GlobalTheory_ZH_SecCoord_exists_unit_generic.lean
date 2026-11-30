-- Prove2me | Theorems.hex_d3.hex_75.Thm_GlobalTheory_ZH_SecCoord_exists_unit_generic
-- name    : GlobalTheory.ZH.SecCoord.exists_unit_generic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:02.957179+00:00
-- url     : https://prove2.me/theorems/d375336b-f197-513b-9dd8-7d849f4ebbe7
-- title:
--   Sec Coord: exists unit generic
-- statement:
--   The Sec Coord construction uses the exists unit generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaModelCoordinatesLocalBasis.lean#L95-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaModelCoordinatesLocalBasis.lean#L95-L116

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEqStatement
import Definitions.hex_81.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleSectionsOfUnimodularTuplesStatement
import Definitions.hex_cd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineOpenOfLocalSectionCombinationLocusStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelCoordinatesLocalBasis
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SecCoord
open GlobalTheory.Points Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}

theorem GlobalTheory.ZH.SecCoord.exists_unit_generic (Q : Clos ρ M U₀ EE) (l : Q.Λ) {W : M.Z.Opens} {b : Matrix S.J S.J Ω}
    {m : Matrix S.J S.J Γ(M.Z, W ⊓ Q.W l)} (hne : ((W ⊓ Q.W l : M.Z.Opens) : Set M.Z).Nonempty)
    (hm : m.map (valF M.pt (W ⊓ Q.W l)) = b * (Q.c l).map (valF M.pt (Q.W l)))
    {K : Type} [Field K] (y : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (β : Ω →+* K)
    (hβ : ∀ U : M.Z.Opens, (U : Set M.Z).Nonempty → ∀ f,
      valR (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) U f = β (valF M.pt U f))
    {w v : S.J → K} (hw : Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) y w)
    (hv : Crd Q.O1 Q.st (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) v) :
    ∃ u : Kˣ, (m.map (valR (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) (W ⊓ Q.W l))) *ᵥ w =
      (u : K) • (b.map β *ᵥ v) := by sorry
