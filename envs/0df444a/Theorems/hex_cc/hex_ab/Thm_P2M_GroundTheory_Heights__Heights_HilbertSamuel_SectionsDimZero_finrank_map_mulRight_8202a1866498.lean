-- Prove2me | Theorems.hex_cc.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_finrank_map_mulRight_8202a1866498
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_finrank_map_mulRight_8202a1866498
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:22.457533+00:00
-- url     : https://prove2.me/theorems/ccab67df-f5cd-5d6f-8c1e-28e6dec57131
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero finrank map mul Right 8202a1866498: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero finrank map mul Right 8202
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero finrank map mul Right 8202a1866498 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero finrank map mul Right 8202a1866498 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L81-L86

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_finrank_map_mulRight_8202a1866498 (L : Subalgebra ℚ Ω) {w : Ω} (hw : w ≠ 0) :
    Module.finrank ℚ ((Subalgebra.toSubmodule L).map (LinearMap.mulRight ℚ w)) = Module.finrank ℚ L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsDimZero».«finrank_map_mulRight» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_finrank_map_mulRight_8202a1866498
