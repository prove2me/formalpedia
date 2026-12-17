-- Prove2me | Theorems.hex_c9.hex_44.Thm_P2M_GlobalTheory_TensRosati_sum_right__330509a48615
-- name    : P2M_GlobalTheory_TensRosati_sum_right__330509a48615
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:49:00.181283+00:00
-- url     : https://prove2.me/theorems/c9447994-0640-5ac2-a6f9-5785cfb845d0
-- title:
--   P2 M Global Theory Tens Rosati sum right  330509a48615: P2 M Global Theory Tens Rosati sum right  330509a48615
-- statement:
--   The P2 M Global Theory Tens Rosati sum right  330509a48615 construction uses the P2 M Global Theory Tens Rosati sum right  330509a48615 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiAdjTensorPowerIntMatrixEndomorphism.lean#L178-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiAdjTensorPowerIntMatrixEndomorphism.lean#L178-L188

import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_78.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjTensorPowerIntMatrixEndomorphism
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair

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
open GlobalTheory GlobalTheory.TensRosati
variable {Q : Type} [AddCommGroup Q] {r : ℕ}

theorem P2M_GlobalTheory_TensRosati_sum_right__330509a48615 (L : Fin r → Fin r → Q) (W A : Matrix (Fin r) (Fin r) ℤ) :
    ∑ i, ∑ j, W i j • ∑ l, A i l • L j l = pair L (W.transpose * A) := by sorry

alias «GlobalTheory».«TensRosati».«sum_right'» := P2M_GlobalTheory_TensRosati_sum_right__330509a48615
