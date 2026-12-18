-- Prove2me | Theorems.hex_5c.hex_d0.Thm_GlobalTheory_HodgeDegSum_exists_div_detOm
-- name    : GlobalTheory.HodgeDegSum.exists_div_detOm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:33.782352+00:00
-- url     : https://prove2.me/theorems/5cd0edc6-7af5-5375-a6fd-c07394e6ba98
-- title:
--   Hodge Deg Sum: exists div det Om
-- statement:
--   The Hodge Deg Sum construction uses the exists div det Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolySumPowFibrePoint.lean#L234-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolySumPowFibrePoint.lean#L234-L279

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_4e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterNumRedCloPull
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyHomog
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_e3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoDetAffDetOm
import Definitions.hex_d1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseOfFlagCpt
import Definitions.hex_3d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentBaseDimEqCmTypeCardMulPq
import Definitions.hex_b6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodChernWeilOfGoodTopChernForm
import Definitions.hex_1d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalFlagProportionalityOfGoodChernWeil
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolySumPowFibrePoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegSum
open CategoryTheory AlgebraicGeometry NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.FlagBundle
open GlobalTheory.FlagMod (ev detChg)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F} {V : Var F} {j : V.X ⟶ gen Z}

theorem GlobalTheory.HodgeDegSum.exists_div_detOm (hL : (FlagMod.detOm Z).IsLB) {f₀ : EigFrame Z (constF e V) (genericPt V ≫ j ≫ genι Z)}
    {S : Fr (ratOf V) Dw.mult 0} {A₀ : Mat Dw.mult V.Fn} (hT : Tied e V j f₀ S A₀) :
    ∃ (Δ : V.Dv) (u : V.Fnˣ), toPic Δ = CechPic.cls _ (pull_isLB hL (j ≫ genι Z)) ∧
      ∀ z, ∀ A ∈ S.S z, (-Δ).GeneratesAt z (u * ∏ τ, (A τ).det) := by sorry
