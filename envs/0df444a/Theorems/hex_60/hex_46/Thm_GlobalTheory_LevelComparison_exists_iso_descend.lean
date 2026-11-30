-- Prove2me | Theorems.hex_60.hex_46.Thm_GlobalTheory_LevelComparison_exists_iso_descend
-- name    : GlobalTheory.LevelComparison.exists_iso_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:07:19.057924+00:00
-- url     : https://prove2.me/theorems/60468e86-458e-44a6-bc40-c9d388078502
-- title:
--   Level Comparison: exists iso descend
-- statement:
--   The Level Comparison construction uses the exists iso descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisationsAgreeAtLevel.lean#L155-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisationsAgreeAtLevel.lean#L155-L193

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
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
open GlobalTheory GlobalTheory.LevelComparison
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}} (q : X ⟶ Y) [Flat q] [Surjective q]

theorem GlobalTheory.LevelComparison.exists_iso_descend [QuasiCompact q] {B B' : Scheme.{0}} {M : LB B} {M' : LB B'} (a : Y ⟶ B') (b : Y ⟶ B)
    {p : X ⟶ B} {p' : X ⟶ B'} (hp : p = q ≫ b) (hp' : p' = q ≫ a) (u : LB.Iso (M'.pull p') (M.pull p))
    (hu : u.IsGen)
    (hinv : ∀ (Z : Scheme.{0}) (g₁ g₂ : Z ⟶ X) (z : Z) (j : M.ι) (j' : M'.ι), g₁ ≫ q = g₂ ≫ q →
      p (g₂ z) ∈ M.U j → p' (g₂ z) ∈ M'.U j' → gw u g₁ z j (fun _ => j') = gw u g₂ z j (fun _ => j')) :
    ∃ v : LB.Iso (M'.pull a) (M.pull b), v.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (j : M.ι) (j' : M'.ι), p (r z) ∈ M.U j → p' (r z) ∈ M'.U j' →
        gw v (r ≫ q) z j (fun _ => j') = gw u r z j (fun _ => j') := by sorry
