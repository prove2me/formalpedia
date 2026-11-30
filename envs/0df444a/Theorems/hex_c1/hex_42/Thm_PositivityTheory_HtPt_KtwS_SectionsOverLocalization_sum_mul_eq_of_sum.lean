-- Prove2me | Theorems.hex_c1.hex_42.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_sum_mul_eq_of_sum
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.sum_mul_eq_of_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:02.65865+00:00
-- url     : https://prove2.me/theorems/c142c457-d048-50ba-a95a-1ae63ba590a8
-- title:
--   Sections Over Localization: sum mul eq of sum
-- statement:
--   The Sections Over Localization construction uses the sum mul eq of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L404-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L404-L415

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

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.sum_mul_eq_of_sum {n : ℤ} {m' : ℕ} {u x' : Fin m' → Ω} {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∑ l, u l * (x' l * (a ^ n * b ^ (-1 : ℤ))) = 1) : ∑ l, u l * x' l = a ^ (-n) * b := by sorry
