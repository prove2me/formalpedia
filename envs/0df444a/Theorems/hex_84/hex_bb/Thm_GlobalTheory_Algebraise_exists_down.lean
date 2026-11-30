-- Prove2me | Theorems.hex_84.hex_bb.Thm_GlobalTheory_Algebraise_exists_down
-- name    : GlobalTheory.Algebraise.exists_down
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:04:38.049616+00:00
-- url     : https://prove2.me/theorems/84bb752c-efc5-407c-806f-82feaaf796e5
-- title:
--   Algebraise: exists down
-- statement:
--   The Algebraise construction uses the exists down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfCompatibleAbelianThickenings.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfCompatibleAbelianThickenings.lean#L61-L73

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {X X' Y Y₂ Z : Scheme.{0}} {L : LB X} {L' : LB X'}

theorem GlobalTheory.Algebraise.exists_down (hL : L.IsLB) (hL' : L'.IsLB) (g : Y ⟶ X) (g' : Y ⟶ X') (v : LB.Iso (L'.pull g') (L.pull g))
    (hv : v.IsGen) {n : ℕ} (b : H0 L n) :
    ∃ s : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => g') (fun _ => (n : ℤ))),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι) (j' : L'.ι), g (r z) ∈ L.U j → g' (r z) ∈ L'.U j' →
        vl b (r ≫ g) z (fun _ => j) = (gw v r z j (fun _ => j')).val ^ n *
          gs r z (LB.wchart L' (fun _ : Fin 1 => g') (fun _ => j')) (s.f fun _ => j') := by sorry
