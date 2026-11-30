-- Prove2me | Theorems.hex_ac.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_inLat_prod_31bffa760325
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_inLat_prod_31bffa760325
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:26:11.05578+00:00
-- url     : https://prove2.me/theorems/acf7ce1f-a7cc-4423-a2f1-f89182e23b91
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational in Lat prod 31bffa760325: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational in Lat prod 31bffa760325
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational in Lat prod 31bffa760325 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational in Lat prod 31bffa760325 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L56-L63

import Mathlib
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
import Definitions.hex_01.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerHeightsirational
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_inLat_prod_31bffa760325 (y : (Σ k, ι k) → Ω) (f : ∀ k, ι k) : InLat y 1 (∏ k, y ⟨k, f k⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerHeightsirational».«inLat_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_inLat_prod_31bffa760325
