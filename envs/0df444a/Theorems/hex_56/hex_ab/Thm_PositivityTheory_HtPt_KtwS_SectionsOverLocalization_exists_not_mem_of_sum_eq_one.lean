-- Prove2me | Theorems.hex_56.hex_ab.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_exists_not_mem_of_sum_eq_one
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_not_mem_of_sum_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:03.312349+00:00
-- url     : https://prove2.me/theorems/56ab2eb3-8ccf-5759-a3ec-7f7a0550809a
-- title:
--   Sections Over Localization: exists not mem of sum eq one
-- statement:
--   The Sections Over Localization construction uses the exists not mem of sum eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L235-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L235-L247

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_not_mem_of_sum_eq_one {T : Subalgebra S Ω} (q : Ideal T) [hq : q.IsPrime] {K : ℕ}
    (a b : Fin K → Ω) (ha : ∀ k, a k ∈ T) (hb : ∀ k, b k ∈ T) (hab : ∑ k, a k * b k = 1) :
    ∃ k, (⟨b k, hb k⟩ : T) ∉ q := by sorry
