-- Prove2me | Theorems.hex_94.hex_8e.Thm_GlobalTheory_FBDescent_exists_fb_gauge
-- name    : GlobalTheory.FBDescent.exists_fb_gauge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:49.061158+00:00
-- url     : https://prove2.me/theorems/948e3cd8-6c4d-5af6-8a8a-7ba554271d74
-- title:
--   FBDescent: exists fb gauge
-- statement:
--   The FBDescent construction uses the exists fb gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L295-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L295-L324

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
variable {O : Type} [CommRing O]

theorem GlobalTheory.FBDescent.exists_fb_gauge [StarRing O] [Algebra R k] [Algebra ℚ k] (hf : Function.Injective (algebraMap R k))
    (B : FB k d O) (h0 : PS k 2 d) (H0 : B.IsCanonGauge k h0)
    (G : Pt R 2 d) (act : O → Pt R 1 d) (ph1 ph2 : PS R 3 d) (sy : PS R 2 d) (ad : O → PS R 2 d)
    (hF : ∀ j, B.G.F j = MvPowerSeries.map (algebraMap R k) (G j))
    (hA : ∀ a j, B.A.act a j = MvPowerSeries.map (algebraMap R k) (act a j))
    (h1 : B.ph1 = MvPowerSeries.map (algebraMap R k) ph1) (h2 : B.ph2 = MvPowerSeries.map (algebraMap R k) ph2)
    (hs : B.sy = MvPowerSeries.map (algebraMap R k) sy)
    (ha : ∀ a, B.ad a = MvPowerSeries.map (algebraMap R k) (ad a)) :
    ∃ B' : FB R d O, B'.G.F = G ∧ B'.A.act = act ∧ B'.ph1 = ph1 ∧ B'.ph2 = ph2 ∧ B'.sy = sy ∧ B'.ad = ad ∧
      ∀ (F : Type) [CommRing F] [Algebra ℚ F] [Algebra k F] [Algebra R F] [IsScalarTower R k F],
        B'.FK F = B.FK F ∧ (∀ a, B'.actK F a = B.actK F a) ∧
        (∀ h, B'.IsCanonGauge F h ↔ B.IsCanonGauge F h) ∧
        B.IsCanonGauge F (MvPowerSeries.map (algebraMap k F) h0) := by sorry
