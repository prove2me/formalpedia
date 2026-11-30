-- Prove2me | Theorems.hex_49.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_rename_2a78893beaf2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_rename_2a78893beaf2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:03.873142+00:00
-- url     : https://prove2.me/theorems/4970666c-d0e0-529e-82c2-acee2f035503
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart Act is Multi Homog rename 2a78893beaf2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Char
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart Act is Multi Homog rename 2a78893beaf2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart Act is Multi Homog rename 2a78893beaf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiHomogRename.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiHomogRename.lean#L21-L42

import Mathlib
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_ed.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiHomogRename
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55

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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowChartAct
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_rename_2a78893beaf2 [DecidableEq K] (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) {f : MvPolynomial (Fin (N + 1)) S}
    {d : ℕ} (hf : f.IsHomogeneous d) :
    IsMultiHomog (rename (fun j => (⟨k₀, e.symm j⟩ : Σ k, ι k)) f) (Pi.single k₀ d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowChartAct».«isMultiHomog_rename» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_rename_2a78893beaf2
