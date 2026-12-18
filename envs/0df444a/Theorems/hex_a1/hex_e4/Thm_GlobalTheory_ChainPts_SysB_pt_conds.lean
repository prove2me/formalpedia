-- Prove2me | Theorems.hex_a1.hex_e4.Thm_GlobalTheory_ChainPts_SysB_pt_conds
-- name    : GlobalTheory.ChainPts.SysB.pt_conds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:03:53.379783+00:00
-- url     : https://prove2.me/theorems/a1e48d8c-107f-5e48-9814-1a884b48acb4
-- title:
--   Sys B: pt conds
-- statement:
--   The Sys B construction uses the pt conds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianBase.lean#L308-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianBase.lean#L308-L358

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_66.hex_a6.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RangeJSubsetAbLocus
import Definitions.hex_14.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.GroupBplus (AffOp IsPropG TorsionMap Tors)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate piMap)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
open GlobalTheory.ChainPts.DualPres GlobalTheory.GroupBplus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {h : B.X ⟶ Z.X}
  {r : ℕ} {x : Fin r → Letter Dw} {Om : AM B (𝓞 E)} {s : ∀ a : Fin Z.m, Fin r → Γ(Om.V, h ⁻¹ᵁ (Z.U a).1)}
variable [Fact p.Prime]
set_option maxHeartbeats 800000

theorem GlobalTheory.ChainPts.SysB.pt_conds (hT : TanSt) (hH : HTSt) (h6 : KerRSt) [IsLocallyNoetherian (Y Z.i).X] (hx : Function.Bijective x)
    (k : IsEqLat Z h x true Om s) (U : AffOp B.X) {t : SAB H (Sp U.Bp)} {φt : t.G.left ⟶ (Y Z.i).t.G.left}
    (hφt : IsGrpPullback t.G (Y Z.i).t.G (U.toX ≫ h ≫ Z.π) φt) {lam : SecBp Om.V U →ₗ[U.Bp] Pdiv.omega t.G}
    (hb : Function.Bijective lam) (hl : FormLink Z h x k.2.2.1.frame U φt lam) {GG : PDivGroup p U.Bp}
    {act : PDivGroup.Action (𝓞 E) GG} {pol : GG ≅ GG.dual} {θ : TorsionMap t.G GG} {ε : (PDivGroup.mu p U.Bp).Tate}
    {τ : Dw.La →+ GG.Tate} (hP : IsPropG Dw t GG act pol θ ε τ) {n : ℕ} (e : GG.height = n)
    (b : Module.Basis (Fin n) ℤ Dw.La) {c : Pdiv.omega t.G →ₗ[U.Bp] GG.omega} (hc : θ.IsOmega c) {η : Fin n → SecBp Om.V U}
    (hη : IsDlog (ct hP e b) e (c ∘ₗ lam) η) {pr : SecBp (GlobalTheory.VB.dual Om.V) U →ₗ[U.Bp] Module.Dual U.Bp (SecBp Om.V U)}
    (hpv : ∀ y w, pr (1 ⊗ₜ y) (1 ⊗ₜ w) = algebraMap Γ(B.X, U.1) U.Bp (GlobalTheory.VB.dualApp y le_rfl w)) {o : ℕ} {π : Γ(B.X, ⊤)}
    {γ : ℕ → U.Bp} (C : RChain p U.Bp n o (cstBp U π) γ (SecBp (GlobalTheory.VB.dual Om.V) U) (SecBp Om.V U))
    (hJ : ∀ y (q : C.L 0), C.j y = Submodule.Quotient.mk q ↔ ∀ j, cstBp U π ∣ q.1 j - pr y (η j))
    (hR : ∀ w, C.ρ w = 0 ↔ w ∈ Submodule.span U.Bp (Set.range η) ⊔ (p : U.Bp) • (⊤ : Submodule U.Bp (SecBp Om.V U)))
    (hdv : cstBp U π ∣ (p : U.Bp)) (y : Z.Pt)
    (ψ : U.Bp →+* ↥(intO ↥y.C.S)) (hψ : (spMap ψ ≫ U.toX) ≫ h = y.z) (a : Fin Z.m) (φ : Γ(Z.X, (Z.U a).1) →+* ↥y.C.S)
    (hφ : spMap φ ≫ Z.chart a = y.gen) :
    (∀ (e : Fin r → Γ(GlobalTheory.VB.dual Om.V, U.1)) (he : GlobalTheory.VB.IsFrame e),
      JCond Z h x (fun a => (k.2.2.1.frame a).dual) π y (spMap ψ ≫ U.toX) a φ he (C.kerJ ψ fun l => 1 ⊗ₜ e l)) ∧
    ∀ (e : Fin r → Γ(Om.V, U.1)) (he : GlobalTheory.VB.IsFrame e),
      RCond Z h (fun i => x i.rev) (isEqLat_rev k).2.2.1.frame y (spMap ψ ≫ U.toX) a φ he (C.kerR ψ fun l => 1 ⊗ₜ e l) := by sorry
