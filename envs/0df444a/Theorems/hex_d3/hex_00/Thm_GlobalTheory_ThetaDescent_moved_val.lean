-- Prove2me | Theorems.hex_d3.hex_00.Thm_GlobalTheory_ThetaDescent_moved_val
-- name    : GlobalTheory.ThetaDescent.moved_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:39:31.915783+00:00
-- url     : https://prove2.me/theorems/d30012ee-767e-595d-94ed-8edde2e2f7d5
-- title:
--   Theta Descent: moved val
-- statement:
--   The Theta Descent construction uses the moved val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkDescendsAlongBaseChange.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkDescendsAlongBaseChange.lean#L56-L70

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaDescent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar GlobalTheory.ThetaBaseChange
  GlobalTheory.FamFieldPull
variable {S S' W : Scheme.{0}} {g : S' ⟶ S} {t : W ⟶ S} {t' : W ⟶ S'}
variable {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {Φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left}
omit [GrpObj A] [GrpObj A']

theorem GlobalTheory.ThetaDescent.moved_val {v : LB.Iso L' (L.pull Φ)} {ω : (Over.mk t ⊗ A).left ⟶ (Over.mk t' ⊗ A').left}
    {Ω : (Over.mk t' ⊗ A').left ⟶ (Over.mk t ⊗ A).left} (hΩ : Ω ≫ ω = 𝟙 _)
    (H₂ : Ω ≫ (snd (Over.mk t) A).left = (snd (Over.mk t') A').left ≫ Φ) {k : ℤ}
    {s' : LB.Sec (LPow A' L' k (Over.mk t'))} {s : LB.Sec (LPow A L k (Over.mk t))} (m : Moved v ω s' s)
    {Z : Scheme.{0}} (r : Z ⟶ (Over.mk t' ⊗ A').left) (z : Z) {J J'} (hJ : Good L z J) (hJ' : Good L' z J') :
    secVal s (r ≫ Ω) z J = (wGerm v z J J' (r ≫ (snd (Over.mk t') A').left) ^ k).val * secVal s' r z J' := by sorry
