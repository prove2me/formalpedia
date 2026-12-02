-- Prove2me | Theorems.hex_ab.hex_49.Thm_GlobalTheory_CompanionTheory_HtLink_exists_denom
-- name    : GlobalTheory.CompanionTheory.HtLink.exists_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:29:48.178676+00:00
-- url     : https://prove2.me/theorems/ab494328-7af6-5e51-9939-a177ccf9e7c5
-- title:
--   Ht Link: exists denom
-- statement:
--   The Ht Link construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkLoc.lean#L130-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkLoc.lean#L130-L177

import Mathlib
import Definitions.hex_89.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChart
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkLoc
import Theorems.hex_0d.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_exists_denom
import Theorems.hex_65.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_dual_comp
import Theorems.hex_6f.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_exists_denom
import Theorems.hex_12.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_snd_epsMul
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b6.hex_8b.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_snd_epsMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.BT hiding genPt
open GlobalTheory.CompanionTheory.Ar.HTTie
open GlobalTheory.CompanionTheory.Ar.HTChart (dual_comp snd_epsMul)

theorem GlobalTheory.CompanionTheory.HtLink.exists_denom (h455 : type_of% @GlobalTheory.T.lie_model_finite_base_change) {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    {R O : Type} [CommRing R] [CommRing O] [Algebra R O] (S : Submonoid R) [IsLocalization S O]
    (x : Spec (CommRingCat.of R) ⟶ X) {L₀ : Type} [AddCommGroup L₀] [Module R L₀] (M₀ : LieModel G x L₀)
    {z : Spec (CommRingCat.of O) ⟶ X} (hz : Spec.map (CommRingCat.ofHom (algebraMap R O)) ≫ x = z)
    (v : epsAt z ⟶ G) (hv : IsTanAt G z v) :
    ∃ u ∈ S, ∃ b : L₀, Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (algebraMap R O u))) ≫ v.left =
      Spec.map (CommRingCat.ofHom (dualMap (algebraMap R O))) ≫ (M₀.pt b).left := by sorry
