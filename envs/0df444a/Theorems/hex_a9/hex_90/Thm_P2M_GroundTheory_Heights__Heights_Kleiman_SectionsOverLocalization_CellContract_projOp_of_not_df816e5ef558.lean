-- Prove2me | Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:02:47.611481+00:00
-- url     : https://prove2.me/theorems/a990a569-db54-5441-b089-a73be4d597f5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op of not df816e5ef558: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract p
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op of not df816e5ef558 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op of not df816e5ef558 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L297-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L297-L299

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
omit [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558 {T : Finset K} {f : (∀ k, Finset (ι k)) → Ω} {I : ∀ k, Finset (ι k)}
    (h : ¬ (Good y I ∧ ∀ j ∈ T, (I j).card = 1)) : projOp y c T f I = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«projOp_of_not» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
