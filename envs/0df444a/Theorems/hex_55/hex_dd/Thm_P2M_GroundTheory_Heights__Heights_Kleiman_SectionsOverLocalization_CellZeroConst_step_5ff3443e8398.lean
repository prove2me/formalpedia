-- Prove2me | Theorems.hex_55.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_step_5ff3443e8398
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_step_5ff3443e8398
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:32:16.316029+00:00
-- url     : https://prove2.me/theorems/55ddb521-b827-5fdc-a5bb-e7e61f0794ee
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const step 5ff3443e8398: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const step 5f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const step 5ff3443e8398 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const step 5ff3443e8398 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L122-L134

import Mathlib
import Definitions.hex_4b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerMore
import Definitions.hex_5c.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellMeetsPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellZeroConst
variable {K : Type} [Fintype K] {ι : K → Type}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_step_5ff3443e8398 (S : Type) [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
    (s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0 → Ω) (hs : cellD S y 0 s = 0) (d : ∀ k, ι k)
    (hd : ∀ l, y ⟨l, d l⟩ ≠ 0) (k : K) (j : ι k) (hj : y ⟨k, j⟩ ≠ 0) :
    s (pt d) = s (pt (Function.update d k j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellZeroConst».«step» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_step_5ff3443e8398
