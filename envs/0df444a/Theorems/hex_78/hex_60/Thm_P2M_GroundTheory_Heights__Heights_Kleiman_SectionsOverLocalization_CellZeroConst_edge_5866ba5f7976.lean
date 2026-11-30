-- Prove2me | Theorems.hex_78.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_edge_5866ba5f7976
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_edge_5866ba5f7976
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:40.977265+00:00
-- url     : https://prove2.me/theorems/78603966-5096-58bb-b18a-f7aa21554bc9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const edge 5866ba5f7976: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const edge 58
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const edge 5866ba5f7976 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const edge 5866ba5f7976 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L31-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L31-L120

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_edge_5866ba5f7976 (S : Type) [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
    (s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0 → Ω) (hs : cellD S y 0 s = 0) (d : ∀ k, ι k) (k : K)
    {i i' : ι k} (hii : i < i') (hd : ∀ l, l ≠ k → y ⟨l, d l⟩ ≠ 0) (hi : y ⟨k, i⟩ ≠ 0)
    (hi' : y ⟨k, i'⟩ ≠ 0) :
    s (pt (Function.update d k i)) = s (pt (Function.update d k i')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellZeroConst».«edge» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_edge_5866ba5f7976
