-- Prove2me | Theorems.hex_98.hex_82.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_generates_of_generatesOver
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.generates_of_generatesOver
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:09:00.842317+00:00
-- url     : https://prove2.me/theorems/9882e2bc-7b9b-5c76-ad1b-2f9399ec0714
-- title:
--   Sections Over Localization: generates of generates Over
-- statement:
--   The Sections Over Localization construction uses the generates of generates Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L515-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L515-L546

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

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.generates_of_generatesOver (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {n' : ℕ} (x' : Fin n' → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    (hsecs : ∀ l, x' l ∈ Q.secs) (I : Kleiman.Chart x) :
    Submodule.span (Kleiman.chartRing S x I) (Set.range x') = Q.sub I := by sorry
