-- Prove2me | Theorems.hex_85.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isSmoothHerm_ofCone_e22a51faabfb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isSmoothHerm_ofCone_e22a51faabfb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:15:01.805053+00:00
-- url     : https://prove2.me/theorems/854044a1-7bdb-58a2-9891-74bf804bef13
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Smooth Herm of Cone e22a51faabfb: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Smooth Herm of Cone e22a51
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Smooth Herm of Cone e22a51faabfb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Top is Smooth Herm of Cone e22a51faabfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageTop.lean#L62-L66

import Mathlib
import Definitions.hex_6b.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageTop
import Definitions.hex_00.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGraphChangeOfModel
import Definitions.hex_69.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphDeg
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageTop
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isSmoothHerm_ofCone_e22a51faabfb {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) :
    IsSmoothHerm (HermLine.ofCone m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageTop».«isSmoothHerm_ofCone» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageTop_isSmoothHerm_ofCone_e22a51faabfb
