-- Prove2me | Theorems.hex_6b.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_meets_rem_d005aa7bf4cc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_meets_rem_d005aa7bf4cc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:50.422574+00:00
-- url     : https://prove2.me/theorems/6bd5df20-219a-5525-9e5b-cddc8c5c76e4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract meets rem d005aa7bf4cc: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract meets
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract meets rem d005aa7bf4cc construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract meets rem d005aa7bf4cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L302-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L302-L303

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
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
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_meets_rem_d005aa7bf4cc {I : ∀ k, Finset (ι k)} (hI : CellMeets y I) (p : Σ k, ι k) : CellMeets y (rem I p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«meets_rem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_meets_rem_d005aa7bf4cc
