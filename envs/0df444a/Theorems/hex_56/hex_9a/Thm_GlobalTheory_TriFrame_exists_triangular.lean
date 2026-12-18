-- Prove2me | Theorems.hex_56.hex_9a.Thm_GlobalTheory_TriFrame_exists_triangular
-- name    : GlobalTheory.TriFrame.exists_triangular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:41:52.72741+00:00
-- url     : https://prove2.me/theorems/569a0589-8c4f-5f1d-9b43-5f1e992f516f
-- title:
--   Tri Frame: exists triangular
-- statement:
--   The Tri Frame construction uses the exists triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassTateTwistPullback.lean#L186-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassTateTwistPullback.lean#L186-L220

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivSymmPair
import Definitions.hex_41.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePointsStatement
import Definitions.hex_6a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowNormPosOfUnitStatement
import Definitions.hex_e1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularMatrixChainPointsStatement
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularReversedChainPointsStatement
import Definitions.hex_5b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistPullback
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.VB GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull GlobalTheory.FieldPtGlue GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TriFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW
variable [IsDiscreteValuationRing (Z.i.c.V W)] {B : Vert.Model (Z.i.c.V W)} (hB : GlobalTheory.IsNormalScheme B.X) {h : B.X ⟶ Z.X}
  {r : ℕ} {x : Fin r → Letter Dw} {b : Bool} {F : B.X.Modules} {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)}
  {st : Fin r → ((E →+* ℂ) × ℕ) ⊕ ℕ} (M : ∀ i, LineModel Z b (st i) (x i)) {a : Fin Z.m}
  (ha : genericPoint B.X ∈ h ⁻¹ᵁ (Z.U a).1) (hvb : IsVB F r)
include hB ha hvb

theorem GlobalTheory.TriFrame.exists_triangular {d : Bool} (hF : IsLat Z h x d b F s) (σ : Fin r ≃ Fin r)
    (hN : StepNorms Dw p (fun i => st (σ i)) fun i => x (σ i)) (q : B.X) :
    ∃ (V V' : B.X.Opens) (hV : V' ≤ V) (e : Fin r → Γ(F, V)) (he : VB.IsFrame e) (k : ∀ i, Fin (M i).L.n)
      (hk : ∀ i, V' ≤ h ⁻¹ᵁ (M i).L.U (k i)) (P : GL (Fin r) Γ(B.X, V')), q ∈ V' ∧
      (∀ l j, j < l → ((P : Matrix (Fin r) (Fin r) Γ(B.X, V')).map (resG B.X (inf_le_left : V' ⊓ h ⁻¹ᵁ (Z.U a).1 ≤ V')) *
        (Matrix.of fun l j => coef d he (hF.frame a) l (σ j)).map (resG B.X (inf_le_inf_right _ hV))) l j = 0) ∧
      ∀ j, ((P : Matrix (Fin r) (Fin r) Γ(B.X, V')).map (resG B.X (inf_le_left : V' ⊓ h ⁻¹ᵁ (Z.U a).1 ≤ V')) *
        (Matrix.of fun l j => coef d he (hF.frame a) l (σ j)).map (resG B.X (inf_le_inf_right _ hV))) j j *
          resG B.X (le_inf inf_le_right (inf_le_left.trans (hk (σ j))))
            (pullFn h (Z.U a).1 (M (σ j)).L ((M (σ j)).r a) (k (σ j))) = 1 := by sorry
