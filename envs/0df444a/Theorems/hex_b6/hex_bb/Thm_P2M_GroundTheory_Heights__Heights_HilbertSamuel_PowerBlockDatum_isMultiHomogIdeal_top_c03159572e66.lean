-- Prove2me | Theorems.hex_b6.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_isMultiHomogIdeal_top_c03159572e66
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_isMultiHomogIdeal_top_c03159572e66
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:01:47.401742+00:00
-- url     : https://prove2.me/theorems/b6bb3987-ba1b-5651-b985-55bbeb74dfa8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum is Multi Homog Ideal top c03159572e66: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum is Multi Homog Ideal to
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum is Multi Homog Ideal top c03159572e66 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum is Multi Homog Ideal top c03159572e66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockDatum.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockDatum.lean#L27-L34

import Mathlib
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_14.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockArith
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMetric
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_d6.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
import Definitions.hex_f9.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockDatum

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_isMultiHomogIdeal_top_c03159572e66 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    IsMultiHomogIdeal (⊤ : Ideal (MRing ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockDatum».«isMultiHomogIdeal_top» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_isMultiHomogIdeal_top_c03159572e66
