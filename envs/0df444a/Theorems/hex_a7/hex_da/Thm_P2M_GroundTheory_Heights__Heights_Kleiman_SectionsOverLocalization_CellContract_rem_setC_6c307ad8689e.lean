-- Prove2me | Theorems.hex_a7.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_setC_6c307ad8689e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_setC_6c307ad8689e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:33:14.608169+00:00
-- url     : https://prove2.me/theorems/a7da96b8-bbb8-5a29-a0ca-8e081942868a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem set C 6c307ad8689e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem se
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem set C 6c307ad8689e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem set C 6c307ad8689e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L187-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L187-L196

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_setC_6c307ad8689e {c : ∀ k, ι k} {T : Finset K} {I : ∀ k, Finset (ι k)} {l : K} (i : ι l) (hl : l ∉ T) :
    setC c T (rem I ⟨l, i⟩) = rem (setC c T I) ⟨l, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«rem_setC» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_setC_6c307ad8689e
