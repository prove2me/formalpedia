-- Prove2me | Theorems.hex_ce.hex_45.Thm_PositivityTheory_HtPt_Gf_mseg_ne_zero
-- name    : PositivityTheory.HtPt.Gf.mseg_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:15.750607+00:00
-- url     : https://prove2.me/theorems/ce45127f-ad08-4230-b4e3-3044b8e7f170
-- title:
--   Gf: mseg ne zero
-- statement:
--   The Gf construction uses the mseg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GfForms.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GfForms.lean#L109-L113

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_2a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_weight_blockWeight_3721b3973afe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open GroundTheory.Heights₂.Heights.NumbersDVR (blockWeight bundleIdx pairProjCoord projCoord segreVec)
open GroundTheory.Heights₂.Heights.Bridge (isMultiHomog_iff weight_blockWeight)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (J k)]

theorem PositivityTheory.HtPt.Gf.mseg_ne_zero {y : (Σ k, J k) → Ω} {W : Ideal (MRing J)} (hle : mCoordIdeal y ≤ W) {s : ∀ k, J k}
    (hs : ∀ k, (X ⟨k, s k⟩ : MRing J) ∉ W) : mseg y s ≠ 0 := by sorry
