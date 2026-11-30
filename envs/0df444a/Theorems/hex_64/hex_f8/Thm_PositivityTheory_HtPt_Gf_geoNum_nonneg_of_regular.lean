-- Prove2me | Theorems.hex_64.hex_f8.Thm_PositivityTheory_HtPt_Gf_geoNum_nonneg_of_regular
-- name    : PositivityTheory.HtPt.Gf.geoNum_nonneg_of_regular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:28.499489+00:00
-- url     : https://prove2.me/theorems/64f80ccd-8cc1-481f-ad9e-f33ff0b34c9b
-- title:
--   Gf: geo Num nonneg of regular
-- statement:
--   The Gf construction uses the geo Num nonneg of regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeoNumNonnegOfRegular.lean#L13-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeoNumNonnegOfRegular.lean#L13-L82

import Mathlib
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_ee.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSectionNef
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_23.hex_10.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeoNumNonnegOfRegular
import Theorems.hex_c2.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_comap_map_eq_b61ea525f670
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.Bridge.GeoNum (red red_surjective ker_red comap_map_eq quotEquiv)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem PositivityTheory.HtPt.Gf.geoNum_nonneg_of_regular (p : ℕ) [Fact p.Prime] {W : Ideal (MRing J)} (hW : IsMultiProjPrime W)
    (hp : (p : MRing J) ∈ W) (hdim : ringKrullDim (MRing J ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞))
    {f g : MRing J} {bf bg : K → ℕ} {a : K → ℤ} (hf : IsMultiHomog f bf) (hg : IsMultiHomog g bg)
    (ha : ∀ k, (bf k : ℤ) - bg k = a k) (hfW : f ∉ W) (hgW : g ∉ W)
    (hreg : ∀ t : ∀ k, J k, (∀ k, (X ⟨k, t k⟩ : MRing J) ∉ W) → ∃ (n : ℕ) (c : K → ℕ) (v : MRing J),
      ¬ p ∣ n ∧ n * mon t c * f - v * g ∈ W) : 0 ≤ geoNum 1 W (fun _ => a) := by sorry
