-- Prove2me | Theorems.hex_ce.hex_16.Thm_P2M_LevelTowerAlt_Comparison__pull_on_36698ce05bca
-- name    : P2M_LevelTowerAlt_Comparison__pull_on_36698ce05bca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:55.467406+00:00
-- url     : https://prove2.me/theorems/ce1691f1-6e00-5eb0-94fe-f782cf2ec89a
-- title:
--   P2 M Level Tower Alt Comparison  pull on 36698ce05bca: P2 M Level Tower Alt Comparison  pull on 36698ce05bca
-- statement:
--   The P2 M Level Tower Alt Comparison  pull on 36698ce05bca construction uses the P2 M Level Tower Alt Comparison  pull on 36698ce05bca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HtLabelCongr.lean#L76-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/HtLabelCongr.lean#L76-L136

import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Definitions.hex_db.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginComparisonSubset
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_64.hex_b6.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HtLabelCongr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c9.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_2e.hex_df.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l}

theorem P2M_LevelTowerAlt_Comparison__pull_on_36698ce05bca {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'}
    {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)]
    {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'} (B : HodgeCpt Y S y) (A : HodgeCpt Y S y') (g : A.X ⟶ B.X)
    (x : Sp Ω ⟶ Xo.XF c) (hx : B.ξ ≫ B.f = x ≫ Y.j) (hdisc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S)
    (hvb : ∀ p ∈ S, ∀ s, ((B.M.htOm B.t.PP.L (p ^ B.R p)).map (B.Vgen s).dualRestrict).IsVBOn {q | InFibre B.ξ p q}
      (labelRk D s) ⊤)
    (hd : GlobalTheory.CompanionTheory.Ar.Dominates A.ξ B.ξ g i) (hf : g ≫ B.f = A.f) (hR : ∀ p ∈ S, A.R p = B.R p) :
    ∃ (j : B.Li →+ A.Li) (m : SABMap A.t B.t g), IsExtOver i j ∧
      (∀ a, (A.M.pt (j a)).left ≫ m.φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (B.M.pt a).left) ∧
      ∀ s, A.V s = (B.V s).pull A.ξ g j := by sorry

alias «LevelTowerAlt».«Comparison₂».«pull_on» := P2M_LevelTowerAlt_Comparison__pull_on_36698ce05bca
