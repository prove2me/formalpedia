-- Prove2me | Theorems.hex_af.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_one_nonneg_1daa57818519
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_one_nonneg_1daa57818519
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:10:55.031504+00:00
-- url     : https://prove2.me/theorems/afa38f3e-e50f-5a38-9093-f974f8698326
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one one nonneg 1daa57818519: P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one one nonneg 1daa57
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one one nonneg 1daa57818519 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one one nonneg 1daa57818519 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftNefBig.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftNefBig.lean#L30-L36

import Mathlib
import Definitions.hex_04.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftNefBig
import Definitions.hex_84.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefPlusAmpleDegree
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ShiftedNefBig
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_one_nonneg_1daa57818519 (W : Ideal (MRing ι)) : 0 ≤ geoNum 1 W (fun _ => (1 : K → ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftedNefBig».«geoNum_one_one_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_one_nonneg_1daa57818519
