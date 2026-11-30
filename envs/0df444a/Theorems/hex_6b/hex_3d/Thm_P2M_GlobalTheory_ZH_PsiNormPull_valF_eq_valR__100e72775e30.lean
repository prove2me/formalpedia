-- Prove2me | Theorems.hex_6b.hex_3d.Thm_P2M_GlobalTheory_ZH_PsiNormPull_valF_eq_valR__100e72775e30
-- name    : P2M_GlobalTheory_ZH_PsiNormPull_valF_eq_valR__100e72775e30
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:48.733055+00:00
-- url     : https://prove2.me/theorems/6b3dabb3-6811-5509-ac0c-a0848333f385
-- title:
--   P2 M Global Theory ZH Psi Norm Pull val F eq val R  100e72775e30: P2 M Global Theory ZH Psi Norm Pull val F eq val R  100e72775e30
-- statement:
--   The P2 M Global Theory ZH Psi Norm Pull val F eq val R  100e72775e30 construction uses the P2 M Global Theory ZH Psi Norm Pull val F eq val R  100e72775e30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormPsiPullLocalRingsOfIntegers.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormPsiPullLocalRingsOfIntegers.lean#L17-L19

import Mathlib
import Definitions.hex_20.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_OLinBaseChangeSt
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_UniformityLowerBounds
import Definitions.hex_d5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormPsiPullLocalRingsOfIntegers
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PsiNormPull

theorem P2M_GlobalTheory_ZH_PsiNormPull_valF_eq_valR__100e72775e30 {F : Type} [Field F] {X : Scheme.{0}} (x : Sp F ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    valF x U f = valR x U f := by sorry

alias «GlobalTheory».«ZH».«PsiNormPull».«valF_eq_valR'» := P2M_GlobalTheory_ZH_PsiNormPull_valF_eq_valR__100e72775e30
