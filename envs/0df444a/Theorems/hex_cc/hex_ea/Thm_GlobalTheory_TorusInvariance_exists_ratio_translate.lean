-- Prove2me | Theorems.hex_cc.hex_ea.Thm_GlobalTheory_TorusInvariance_exists_ratio_translate
-- name    : GlobalTheory.TorusInvariance.exists_ratio_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:19:17.276259+00:00
-- url     : https://prove2.me/theorems/cceaae4a-5a1b-55f5-b9b1-a46a52824a73
-- title:
--   Torus Invariance: exists ratio translate
-- statement:
--   The Torus Invariance construction uses the exists ratio translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ComparisonTorusInvariant.lean#L408-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ComparisonTorusInvariant.lean#L408-L421

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.TorusInvariance.exists_ratio_translate {S B B' : Scheme.{0}} {T H : Over S} [GrpObj H] (i : T ⟶ H) {M : LB B} {M' : LB B'}
    (hM : M.IsLB) (hM' : M'.IsLB) {F : H.left ⟶ B} {F' : H.left ⟶ B'} (u : LB.Iso (M'.pull F') (M.pull F))
    (hu : u.IsGen) (h : ∀ (Z : Over S) (t : Z ⟶ T) (y : Z ⟶ H), ((t ≫ i) * y).left ≫ F = y.left ≫ F)
    (h' : ∀ (Z : Over S) (t : Z ⟶ T) (y : Z ⟶ H), ((t ≫ i) * y).left ≫ F' = y.left ≫ F') :
    ∃ ρ : Γ((T ⊗ H).left, ⊤)ˣ, ∀ (Z : Over S) (t : Z ⟶ T) (y : Z ⟶ H) (z : Z.left) (j : M.ι) (j' : M'.ι),
      F (y.left z) ∈ M.U j → F' (y.left z) ∈ M'.U j' →
      gw u ((t ≫ i) * y).left z j (fun _ => j') =
        gm (𝟙 Z.left) z ⊤ (pullTop (lift t y) ρ) * gw u y.left z j (fun _ => j') := by sorry
