-- Prove2me | Theorems.hex_54.hex_62.Thm_GlobalTheory_FlagTan_IsKS_row
-- name    : GlobalTheory.FlagTan.IsKS.row
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:24:41.753493+00:00
-- url     : https://prove2.me/theorems/54620644-83b7-54ef-a796-856538f0d7d5
-- title:
--   Is KS: row
-- statement:
--   The Is KS construction uses the row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFlagHodgeIndexVanishing.lean#L142-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFlagHodgeIndexVanishing.lean#L142-L217

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_43.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixExistsStatement
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_b5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFlagHodgeIndexVanishing
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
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
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
open GlobalTheory.DeRham GlobalTheory.Cris GlobalTheory.Published ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {K : Type} [Field K] [Algebra c.F K]

theorem GlobalTheory.FlagTan.IsKS.row (P : AbelianDeRham) {Φ : Finset (E →+* ℂ)} {y : FrPt Xo c K} {x' : Sp (DualNumber K) ⟶ Xo.X}
    {M : HIx Dw Φ → K} (hM : IsKS Φ y x' M) {B : Over (Sp K)} [GrpObj B] {B' : Over (Sp (DualNumber K))} [GrpObj B']
    {ρ : B.left ⟶ Xo.univ.t.G.left} {ρ' : B'.left ⟶ Xo.univ.t.G.left} {j : B.left ⟶ B'.left}
    (hj : IsGrpPullback B B' (DeRham.epsRed K) j) {b₂ : LinearMap.BilinForm K (HdR B)}
    {vb : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → (epsR K ⟶ B)} {kb : (Σ σ : E →+* ℂ, Fin (Dw.mult σ)) → HdR B}
    (hρ : IsGrpPullback B Xo.univ.t.G y.x ρ) (hρ' : IsGrpPullback B' Xo.univ.t.G x' ρ') (e₂ : j ≫ ρ' = ρ)
    (hpol₂ : IsPolForm (dp0 K) (𝟙 _) B (Xo.univ.t.PP.L.pull ρ) b₂) (hv : ∀ σ k, (vb σ k).left ≫ ρ = y.u σ k)
    (hl₂ : ∀ σ k, DeRham.IsLieImage (kb ⟨σ, k⟩) (vb σ k)) (τ : Φ) (r : Fin (Dw.mult (conjEmb τ.1))) {f₂ : HdR B}
    (hf₂ : f₂ ∈ Fil B) (hd₂ : ∀ k, b₂ f₂ (kb k) = @ite K (k = ⟨conjEmb τ.1, r⟩) (Classical.propDecidable _) 1 0) :
    ∃ w, IsLieComb (fun b => M ⟨τ, r, b⟩) (vb τ.1) w ∧ IsKSValue hj f₂ w := by sorry
