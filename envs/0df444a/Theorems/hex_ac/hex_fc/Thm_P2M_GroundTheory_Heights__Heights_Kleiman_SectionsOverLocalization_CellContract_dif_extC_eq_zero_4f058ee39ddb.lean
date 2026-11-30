-- Prove2me | Theorems.hex_ac.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_extC_eq_zero_4f058ee39ddb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_extC_eq_zero_4f058ee39ddb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:22.568223+00:00
-- url     : https://prove2.me/theorems/acfcb8a8-fcbd-5f50-a03e-674f209a6384
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif ext C eq zero 4f058ee39ddb: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contrac
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif ext C eq zero 4f058ee39ddb construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif ext C eq zero 4f058ee39ddb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L670-L683
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L670-L683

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
variable (S : Type) [CommRing S] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_extC_eq_zero_4f058ee39ddb {q : ℕ} {s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι (q + 1) → Ω} (hs : cellD S y (q + 1) s = 0)
    (J : ∀ k, Finset (ι k)) : dif y (extC (q + 1) s) J = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«dif_extC_eq_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_extC_eq_zero_4f058ee39ddb
