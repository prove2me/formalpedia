-- Prove2me | Theorems.hex_9f.hex_64.Thm_GlobalTheory_LabTrans_Tower_isPullGtF
-- name    : GlobalTheory.LabTrans.Tower.isPullGtF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:30:43.076857+00:00
-- url     : https://prove2.me/theorems/9f64f6c1-2e08-5b51-a874-5cca8ae33138
-- title:
--   Tower: is Pull Gt F
-- statement:
--   The Tower construction uses the is Pull Gt F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullFib.lean#L157-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullFib.lean#L157-L180

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricRankOne
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_92.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftFiniteCover
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_fa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullFib
import Theorems.hex_a7.hex_2f.Thm_GlobalTheory_ConstModel_IsComp_isPullGtF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.LabTrans
open GlobalTheory.ArcPull GlobalTheory.ArcQ GlobalTheory.TorusExt ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.PsiEvenPull (proj)
variable {K₀ K₁ K : Type} [CommRing K₀] [IsDomain K₀] [CommRing K₁] [IsDomain K₁] [CommRing K] [IsDomain K]
  {α : K₀ →+* K₁} {β : K₁ →+* K} {θ : K₀ →+* K} {D₀ : DegPre K₀} {D₁ : DegPre K₁} {D : DegPre K}
variable {h₁ : IsPullDeg α D₀ D₁} {h₂ : IsPullDeg β D₁ D} {h : IsPullDeg θ D₀ D}

theorem GlobalTheory.LabTrans.Tower.isPullGtF (C : Tower h₁ h₂ h) {F : Type} [Field F] [Algebra (FractionRing K₀) F]
    [Algebra (FractionRing K₁) F] [Algebra (FractionRing K) F] (hF : Compat θ F) {g : GtPtF D₀ F}
    {g' : GtPtF D₁ F} {g'' : GtPtF D F} (H : IsPullGtF α h₁ F g g') (H' : IsPullGtF β h₂ F g' g'') :
    IsPullGtF θ h F g g'' := by sorry
