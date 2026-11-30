-- Prove2me | Theorems.hex_94.hex_cb.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_locIn_comap_eq
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.locIn_comap_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:54.161014+00:00
-- url     : https://prove2.me/theorems/94cb3055-0f4f-55a2-9e46-b5589118ed8a
-- title:
--   Sections Over Localization: loc In comap eq
-- statement:
--   The Sections Over Localization construction uses the loc In comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L136-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L136-L163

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

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.locIn_comap_eq (A T : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] (hT : T ≤ locAlg A p)
    (hA : ∀ a ∈ A, a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn T ((locMax A p).comap (Subalgebra.inclusion hT))) :
    IndefiniteRowSideFullHecke.Kleiman2.locIn T ((locMax A p).comap (Subalgebra.inclusion hT)) = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry
