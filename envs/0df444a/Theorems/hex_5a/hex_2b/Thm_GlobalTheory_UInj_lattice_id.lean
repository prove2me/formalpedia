-- Prove2me | Theorems.hex_5a.hex_2b.Thm_GlobalTheory_UInj_lattice_id
-- name    : GlobalTheory.UInj.lattice_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:58:49.234634+00:00
-- url     : https://prove2.me/theorems/5a2b22b5-28cb-5fa7-add4-4dd15db7854e
-- title:
--   UInj: lattice id
-- statement:
--   The UInj construction uses the lattice id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalInjectionsAgreeCanonicalFamilyCoordinates.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalInjectionsAgreeCanonicalFamilyCoordinates.lean#L31-L58

import Mathlib
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnTorusComp
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalLatticeIdentificationEqId
import Definitions.hex_8b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothConeSumGeneratorsEqOfCommonInteriorPoint
import Definitions.hex_40.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalCoordsEqOfMatchingData
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointPairsLowerBase
import Definitions.hex_57.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCDvrTwoEmbeddings
import Definitions.hex_fc.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseOfPullbackInjectiveDomains
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodPartMemTautologicalPointTorsionStatement
import Definitions.hex_a5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalPointTransportFieldMapStatement
import Definitions.hex_f7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalBaseMatchingMonomialsRatioUnitStatement
import Definitions.hex_3b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataNsmulRescaleKeepsLawsStatement
import Definitions.hex_3a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseInjectionsAgreeStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalBaseNsmulDegenerationDataStatement
import Definitions.hex_14.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromTautBaseOfRescaledPullbackMonomialStatement
import Definitions.hex_b3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfMumfordBundleTorsionPresentationsStatement
import Definitions.hex_6d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProdZpowEqBalancedFormsBasisStatement
import Definitions.hex_3c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInjectionsAgreeCanonicalFamilyCoordinates
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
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
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon GlobalTheory.PolDeg GlobalTheory.TInj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.UInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.UInj.lattice_id {O : Type} [CommRing O] {bar : O → O} {ψ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] [Module.Free ℤ X] [Module.Finite ℤ X] {m : ℕ} {δ : Fin m → LinearMap.BilinForm ℤ X} (hδ : IsCone bar ψ δ)
    (hdef : ∀ x, x ≠ 0 → ∃ k, 0 < δ k x x) (ga : X ≃ₗ[O] X) (c c' : Fin m → ℕ) (hc : ∀ k, 0 < c k) (hc' : ∀ k, 0 < c' k)
    (he : ∑ k, c k • δ k = ∑ k, c' k • pull ga.toLinearMap (δ k)) {n : ℕ} (hn : 3 ≤ n)
    (hcong : ∀ x, GlobalTheory.Poinc.CongMod n (ga x) x) (x : X) : ga x = x := by sorry
