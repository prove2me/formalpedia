-- Prove2me | Theorems.hex_c0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_gU_pullU_comp
-- name    : ReciprocityTheory.ChartRestriction.G.Out.LBxP.gU_pullU_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:53:16.589463+00:00
-- url     : https://prove2.me/theorems/c0d49ea4-02cb-43c8-b9f6-0e3ac143f660
-- title:
--   LBx P: g U pull U comp
-- statement:
--   The LBx P construction uses the g U pull U comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/GeneratorPullback/PullAlong.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/GeneratorPullback/PullAlong.lean#L29-L34

import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_ExistsGenTransfer
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Theorems.hex_dc.hex_01.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_pullU_res__1e3fd2a0fd54
import Theorems.hex_43.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_pullU
import Theorems.hex_f6.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_pullU_congr
import Theorems.hex_53.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_pullU_res
import Theorems.hex_12.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_res
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.LBxP
open Semi
open ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison (gU unit_ext gU_res gU_pullU gU_pullU_congr gU_pullU_res pullU_res')
variable {X X' Y Y' Z Z' : Scheme.{0}}

theorem ReciprocityTheory.ChartRestriction.G.Out.LBxP.gU_pullU_comp (a : Z ⟶ Y) (h : Y ⟶ X) (U : X.Opens) (u : Γ(X, U)ˣ) (z : Z)
    (hz : z ∈ a ⁻¹ᵁ (h ⁻¹ᵁ U)) (hz' : z ∈ (a ≫ h) ⁻¹ᵁ U) :
    gU z hz (pullU a (h ⁻¹ᵁ U) (pullU h U u)) = gU z hz' (pullU (a ≫ h) U u) := by sorry
