-- Prove2me | Theorems.hex_8b.hex_d9.Thm_GlobalTheory_Mum_OffClosed_exists_gen_off_closed
-- name    : GlobalTheory.Mum.OffClosed.exists_gen_off_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:20:41.805615+00:00
-- url     : https://prove2.me/theorems/8bd957dc-0a71-5d3d-ad56-be49f86ceed1
-- title:
--   Off Closed: exists gen off closed
-- statement:
--   The Off Closed construction uses the exists gen off closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorOffClosedFibreDescended.lean#L127-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorOffClosedFibreDescended.lean#L127-L170

import Mathlib
import Definitions.hex_79.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFarSet
import Definitions.hex_30.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGroupSectionsDenseInFibresStatement
import Definitions.hex_e2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOfTheoremOfCubeTenPointsStatement
import Definitions.hex_d0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPointStatement
import Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointsLiftMulInvStatement
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOffClosedFibreDescended
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.OffClosed

theorem GlobalTheory.Mum.OffClosed.exists_gen_off_closed : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (P' : GlobalTheory.UU.CP G') (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (β : G'.left ⟶ G.left), IsSemiAbelian G → IsGrpPullback G' G M.π β → ∀ (θ : P'.L.L.Sec) (O : G.left.Opens), (∃ g ∈ O, G.hom g = closedPoint R) → (∀ g : G'.left, β g ∈ O → G.hom (β g) = closedPoint R → ∃ i, g ∈ G'.left.basicOpen (θ.f i)) → ∀ y : G.left, G.hom y ≠ closedPoint R → ∃ V : G.left.Opens, y ∈ V ∧ ∃ t : LB.Gen (P'.L.L.pull (β ⁻¹ᵁ V).ι), t.IsGen := by sorry
