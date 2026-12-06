-- Prove2me | Theorems.hex_b1.hex_6c.Thm_GlobalTheory_PolFrame_sqFr_period
-- name    : GlobalTheory.PolFrame.sqFr_period
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:34.805021+00:00
-- url     : https://prove2.me/theorems/b16c6fae-d8e6-5da9-b863-87a732089d30
-- title:
--   Pol Frame: sq Fr period
-- statement:
--   The Pol Frame construction uses the sq Fr period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductAbelianContinuousCoords.lean#L140-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductAbelianContinuousCoords.lean#L140-L162

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianContinuousCoords
import Theorems.hex_a4.hex_92.Thm_GlobalTheory_ArchMetricCompare_ex_add_period
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_WeilExp_le_wchart_iff
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
open GlobalTheory GlobalTheory.PolFrame
open GlobalTheory.ArchMetricCompare (val_iso val_g_self le_pull_iff val_pull_g ex_add_period)
open GlobalTheory.WeilExp (le_wchart_iff)
variable {X Y : Scheme.{0}}
variable {B : Over (Sp ℂ)} [GrpObj B] {L : LB B.left} {g : ℕ} (u : HolUnif B L g)
variable {u}

theorem GlobalTheory.PolFrame.sqFr_period {H : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (hAH : u.IsAH H χ) (l : u.Λ)
    (j : Fin 4 → L.ι) (z w : Fin g → ℂ)
    (h : ⊤ ≤ sqEx u (z, w) ⁻¹ᵁ (LB.LinComb L (sqMaps B) ![1, -1, -1, 1]).U j) :
    sqFr u ![1, -1, -1, 1] j (z, w) =
        Complex.exp (Real.pi * HermFrame.form H w l) * sqFr u ![1, -1, -1, 1] j (z + l, w) ∧
      sqFr u ![1, -1, -1, 1] j (z, w) =
        Complex.exp (Real.pi * HermFrame.form H z l) * sqFr u ![1, -1, -1, 1] j (z, w + l) := by sorry
