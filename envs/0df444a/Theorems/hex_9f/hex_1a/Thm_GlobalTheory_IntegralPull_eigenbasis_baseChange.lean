-- Prove2me | Theorems.hex_9f.hex_1a.Thm_GlobalTheory_IntegralPull_eigenbasis_baseChange
-- name    : GlobalTheory.IntegralPull.eigenbasis_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:26:15.413574+00:00
-- url     : https://prove2.me/theorems/9f1a85d1-a5be-58c6-a143-f5b347011721
-- title:
--   Integral Pull: eigenbasis base Change
-- statement:
--   The Integral Pull construction uses the eigenbasis base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GeneratesOfNonzeroOnSpecialFibre.lean#L483-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GeneratesOfNonzeroOnSpecialFibre.lean#L483-L530

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralGeneratorOfChartPointCdvr
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_07.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelPadicPrincipallyPolarised
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_37.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GeneratesOfNonzeroOnSpecialFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.IntegralPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Matrix

theorem GlobalTheory.IntegralPull.eigenbasis_baseChange {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {V S : Type} [CommRing V] [IsLocalRing V] [IsNoetherianRing V] [CommRing S] (f : V →+* S) (hflat : f.Flat)
    (G : SAB H (Sp V)) (G' : SAB H (Sp S)) (m : SABMap G' G (spMap f)) (ρ : 𝓞 E → V) {n : ℕ}
    (v₀ : Fin n → (epsR V ⟶ G.G)) (h₁ : ∀ k, IsTangent (v₀ k))
    (h₂ : ∀ k x, (v₀ k ≫ G.act.act x).left = spMap (epsScaleR (ρ x)) ≫ (v₀ k).left)
    (h₃ : ∀ w : epsR V ⟶ G.G, IsTangent w → (∀ x, (w ≫ G.act.act x).left = spMap (epsScaleR (ρ x)) ≫ w.left) →
      ∃! cf : Fin n → V, IsLieComb cf v₀ w) :
    ∃ u : Fin n → (epsR S ⟶ G'.G), (∀ k, (u k).left ≫ m.φ = spMap (dualMap f) ≫ (v₀ k).left) ∧
      (∀ k, IsTangent (u k)) ∧
      (∀ k x, (u k ≫ G'.act.act x).left = spMap (epsScaleR (f (ρ x))) ≫ (u k).left) ∧
      ∀ w : epsR S ⟶ G'.G, IsTangent w →
        (∀ x, (w ≫ G'.act.act x).left = spMap (epsScaleR (f (ρ x))) ≫ w.left) →
        ∃! cf : Fin n → S, IsLieComb cf u w := by sorry
