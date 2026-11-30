-- Prove2me | Theorems.hex_77.hex_72.Thm_GlobalTheory_SectionRingIso_vl_trans
-- name    : GlobalTheory.SectionRingIso.vl_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:20:20.841607+00:00
-- url     : https://prove2.me/theorems/7772377b-a890-4f26-9546-d1554ada06e1
-- title:
--   Section Ring Iso: vl trans
-- statement:
--   The Section Ring Iso construction uses the vl trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L34-L39

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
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
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}

theorem GlobalTheory.SectionRingIso.vl_trans {L : LB Y} {n : ℕ} (s : H0 L n) (r : Z ⟶ Y) (z : Z) {j j' : Fin 1 → L.ι}
    (hj : r z ∈ L.U (j 0)) (hj' : r z ∈ L.U (j' 0)) :
    vl s r z j = (gm r z _ (L.g (j 0) (j' 0))).val ^ n * vl s r z j' := by sorry
