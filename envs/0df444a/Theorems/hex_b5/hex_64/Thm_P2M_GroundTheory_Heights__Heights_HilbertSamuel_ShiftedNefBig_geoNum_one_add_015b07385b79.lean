-- Prove2me | Theorems.hex_b5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_add_015b07385b79
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_add_015b07385b79
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:10:56.06679+00:00
-- url     : https://prove2.me/theorems/b56405e1-9dfc-59f4-bb18-e3a6ae187401
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one add 015b07385b79: P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one add 015b07385b79
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one add 015b07385b79 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shifted Nef Big geo Num one add 015b07385b79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftNefBig.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftNefBig.lean#L22-L28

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_add_015b07385b79 (W : Ideal (MRing ι)) (a b : K → ℤ) (q : ℤ) :
    geoNum 1 W (fun _ => q • a + b) = q * geoNum 1 W (fun _ => a) + geoNum 1 W (fun _ => b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftedNefBig».«geoNum_one_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftedNefBig_geoNum_one_add_015b07385b79
