-- Prove2me | Theorems.hex_83.hex_10.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_not_mem_locMax_of_not_mem
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.not_mem_locMax_of_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:09:09.62074+00:00
-- url     : https://prove2.me/theorems/83101b21-36e4-53ba-a444-3aef843591ff
-- title:
--   Sections Over Localization: not mem loc Max of not mem
-- statement:
--   The Sections Over Localization construction uses the not mem loc Max of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L129-L134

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.not_mem_locMax_of_not_mem {A : Subalgebra S Ω} {p : Ideal A} [hp : p.IsPrime] {a : A} (ha : a ∉ p) :
    (⟨a, le_locIn A p a.2⟩ : locAlg A p) ∉ locMax A p := by sorry
