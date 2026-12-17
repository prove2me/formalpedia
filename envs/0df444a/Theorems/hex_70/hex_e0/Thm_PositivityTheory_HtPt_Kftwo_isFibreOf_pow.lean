-- Prove2me | Theorems.hex_70.hex_e0.Thm_PositivityTheory_HtPt_Kftwo_isFibreOf_pow
-- name    : PositivityTheory.HtPt.Kftwo.isFibreOf_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:59:43.090208+00:00
-- url     : https://prove2.me/theorems/70e05d51-00d9-5956-bf27-7c3030d26d2e
-- title:
--   Kftwo: is Fibre Of pow
-- statement:
--   The Kftwo construction uses the is Fibre Of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoSquare.lean#L23-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoSquare.lean#L23-L105

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieCombIffProd
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_fc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFibrePowerAndExternalTensorSectionNonzeroClo
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_75.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoSquare
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels GlobalTheory.KeyUnitModels
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open GlobalTheory GlobalTheory.KeyPow

theorem PositivityTheory.HtPt.Kftwo.isFibreOf_pow {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {G G₂ : Over (Sp R)} [GrpObj G]
    [IsCommMonObj G] [GrpObj G₂] [IsCommMonObj G₂] {j n : ℕ} (p : Out.IsPowGrp G₂ G j) {L : LB G.left} (hL : L.IsLB)
    {M : LB G₂.left} (hM : M.IsLB) (rig : LB.Gen (L.pull (eSec G))) (rig₂ : LB.Gen (M.pull (eSec G₂))) (θ : L.Sec)
    (θ₂ : M.Sec) (v : Fin n → (epsR R ⟶ G)) (v₂ : Fin (j * n) → (epsR R ⟶ G₂)) (a : LB.Iso M (Out.boxLB L p.pr))
    (ha : a.IsGen)
    (pr : LB.Gen.Maps (LB.linCombIso a (K := PUnit) (fun _ => eSec G₂) (fun _ => 1)) rig₂ (Out.boxRig p L rig))
    (pth : ∀ (jj : Fin j → L.ι) (b : M.ι) (h : ∀ i, (Out.boxLB L p.pr).U jj ⊓ M.U b ≤ (p.pr i).left ⁻¹ᵁ L.U (jj i)),
      ∏ i, ((p.pr i).left.appLE _ _ (h i)).hom (θ.f (jj i)) =
        (show Γ(G₂.left, (Out.boxLB L p.pr).U jj ⊓ M.U b) from (a.s (jj, b)).val) * resG _ inf_le_right (θ₂.f b))
    (pv : ∀ (i i' : Fin j) (k : Fin n), v₂ (finProdFinEquiv (i, k)) ≫ p.pr i' = if i = i' then v k else 1)
    {x y : KeyIn R'} (hx₀ : IsFibreOf x G L rig θ v f) (hy : IsKeyPow y x j) : IsFibreOf y G₂ M rig₂ θ₂ v₂ f := by sorry
