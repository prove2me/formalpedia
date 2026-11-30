-- Prove2me | Theorems.hex_d9.hex_c5.Thm_P2M_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_of_pow_mul_mem__8878a9087f36
-- name    : P2M_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_of_pow_mul_mem__8878a9087f36
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:25.042705+00:00
-- url     : https://prove2.me/theorems/d9c51f96-256c-5300-b802-88fef637ba90
-- title:
--   P2 M Positivity Theory Ht Pt Ktw S Sections Over Localization mem of pow mul mem  8878a9087f36: P2 M Positivity Theory Ht Pt Ktw S Sections Over Localization mem of pow mul mem  8878a9087f36
-- statement:
--   The P2 M Positivity Theory Ht Pt Ktw S Sections Over Localization mem of pow mul mem  8878a9087f36 construction uses the P2 M Positivity Theory Ht Pt Ktw S Sections Over Localization mem of pow mul mem  8878a9087f36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L182-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L182-L202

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

theorem P2M_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_of_pow_mul_mem__8878a9087f36 (A : Subalgebra S Ω) (M : Submodule A Ω) {m : ℕ} (e : Fin m → A)
    (he : ∑ c, e c = 1) (t : Ω) (h : ∀ c, ∃ K : ℕ, (e c : Ω) ^ K * t ∈ M) : t ∈ M := by sorry

alias «PositivityTheory».«HtPt».«KtwS».«SectionsOverLocalization».«mem_of_pow_mul_mem'» := P2M_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_of_pow_mul_mem__8878a9087f36
