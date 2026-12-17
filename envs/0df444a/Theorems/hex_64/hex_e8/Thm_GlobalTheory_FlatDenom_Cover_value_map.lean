-- Prove2me | Theorems.hex_64.hex_e8.Thm_GlobalTheory_FlatDenom_Cover_value_map
-- name    : GlobalTheory.FlatDenom.Cover.value_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:02.740013+00:00
-- url     : https://prove2.me/theorems/64e8dea9-5b73-5bf2-b5a1-12e41dfd0f03
-- title:
--   Cover: value map
-- statement:
--   The Cover construction uses the value map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenImmersionCompStructureEqGeneric.lean#L278-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenImmersionCompStructureEqGeneric.lean#L278-L325

import Mathlib
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrPtOfClosedPoint
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
import Definitions.hex_5b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointFactorsOpenImmersion
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelChangeMap
import Definitions.hex_b1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulipointLiftToFinerLevelCompleteDVR
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLevelMultipleSameAdelicPart
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_f6.hex_ae.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtPtUnique
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionCompStructureEqGeneric
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7a.hex_f6.Thm_GlobalTheory_FlatDenom_value_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
open GlobalTheory.FlatDenom
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom GlobalTheory.FlatDenom.Cover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'}
  (Y : Model Xo' c' (algebraMap (𝓞 c'.F) c'.F)) (r : Xo'.XF c' ⟶ Xo.XF c)
  (ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _))

theorem GlobalTheory.FlatDenom.Cover.value_map {R : Type} [CommRing R] {ξ : Sp R ⟶ Y.X} {g : ℕ}
    {e : Fin g → (Sp (DualNumber R) ⟶ Y.t.G.left)} (he : IsTanBasis Y.t ξ e) {Z : Comp Xo c} {f : Rul Xo c}
    {σ₁ σ₂ : E →+* ℂ} (hL : DetLaw Z f σ₁ σ₂) {U₁ U₂ : Matrix (Fin g) (Fin g) R} {L : Type} [CommRing L]
    [IsLocalRing L] [Algebra c.F L] {φ : R →+* L} {yy : Sp L ⟶ Xo'.XF c'} {y : FrPt Xo c L}
    (hy : yy ≫ Y.j = spMap φ ≫ ξ) (hyr : yy ≫ r = GlobalTheory.AllWt.ptF y) (hyZ : LiesOn Z y)
    {M₁ : Matrix (Fin (Dw.mult σ₁)) (Fin g) L} {C₁ : Matrix (Fin g) (Fin (Dw.mult σ₁)) L}
    {M₂ : Matrix (Fin (Dw.mult σ₂)) (Fin g) L} {C₂ : Matrix (Fin g) (Fin (Dw.mult σ₂)) L}
    (h₁ : IsCoord Y r ν ξ e U₁ φ yy y σ₁ M₁ C₁) (h₂ : IsCoord Y r ν ξ e U₂ φ yy y σ₂ M₂ C₂)
    {k : Type} [Field k] [Algebra c.F k] (ι : L →ₐ[c.F] k) {ψ : R →+* k} (hψ : ∀ a, ψ a = ι (φ a))
    {zz : Sp k ⟶ Xo'.XF c'} {z : FrPt Xo c k} (hz : zz ≫ Y.j = spMap ψ ≫ ξ) (hzr : zz ≫ r = GlobalTheory.AllWt.ptF z)
    {M₁' : Matrix (Fin (Dw.mult σ₁)) (Fin g) k} {C₁' : Matrix (Fin g) (Fin (Dw.mult σ₁)) k}
    {M₂' : Matrix (Fin (Dw.mult σ₂)) (Fin g) k} {C₂' : Matrix (Fin g) (Fin (Dw.mult σ₂)) k}
    (h₁' : IsCoord Y r ν ξ e U₁ ψ zz z σ₁ M₁' C₁') (h₂' : IsCoord Y r ν ξ e U₂ ψ zz z σ₂ M₂' C₂')
    (I : Fin (Dw.mult σ₁) → Fin g) (J : Fin (Dw.mult σ₂) → Fin g) :
    evR Xo c f z * (M₁'.submatrix id I).det * (C₂'.submatrix J id).det =
      ι (evR Xo c f y * (M₁.submatrix id I).det * (C₂.submatrix J id).det) := by sorry
