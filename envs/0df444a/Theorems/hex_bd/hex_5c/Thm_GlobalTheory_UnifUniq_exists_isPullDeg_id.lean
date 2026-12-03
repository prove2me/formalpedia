-- Prove2me | Theorems.hex_bd.hex_5c.Thm_GlobalTheory_UnifUniq_exists_isPullDeg_id
-- name    : GlobalTheory.UnifUniq.exists_isPullDeg_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:12:12.672689+00:00
-- url     : https://prove2.me/theorems/bd5cb6a4-ce70-5baa-b692-744111ce658f
-- title:
--   Unif Uniq: exists is Pull Deg id
-- statement:
--   The Unif Uniq construction uses the exists is Pull Deg id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationDegenerationDataUnique.lean#L53-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationDegenerationDataUnique.lean#L53-L97

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisedAbelianSchemesIsoStatement
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Definitions.hex_4f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespondStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespondStatement
import Definitions.hex_1f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IdentificationLinear
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifUniq
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.UnifUniq.exists_isPullDeg_id (D D' : DegPre R) (W : (Spec (CommRingCat.of R)).Opens)
    (hW : genericPoint (Spec (CommRingCat.of R)) ∈ W) (ψW : PsiOn D W)
    (e : D'.P.A ≅ (Over.pullback (specOf (RingHom.id R))).obj D.P.A) (he : IsMonHom e.hom)
    (w : LB.Iso D'.P.L (D.P.L.pull (e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R))))) (hw : w.IsGen)
    (hE : eSec D'.P.A ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)) = eSec D.P.A)
    (hr : PMaps w (K := PUnit) (fun _ => eSec D'.P.A) (fun _ => eSec D.P.A) (fun _ => 1) D'.rig D.rig (𝟙 _))
    (xe : D'.X ≃+ D.X)
    (hc : ∀ x, (D'.c x).left ≫ e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R)) = (D.c (xe x)).left)
    (hψ : ∀ x, PMaps w (K := PUnit) (fun _ => D'.xK x) (fun _ => D.xK (xe x)) (fun _ => -1) (D'.psi x)
      (D.psi (xe x)) (𝟙 _)) :
    ∃ hD : IsPullDeg (RingHom.id R) D D', hD.e = e ∧ HEq hD.w w ∧ hD.xe = xe := by sorry
