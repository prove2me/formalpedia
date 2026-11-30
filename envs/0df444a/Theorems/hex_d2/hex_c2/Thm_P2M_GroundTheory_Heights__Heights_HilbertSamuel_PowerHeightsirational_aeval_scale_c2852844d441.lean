-- Prove2me | Theorems.hex_d2.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_aeval_scale_c2852844d441
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_aeval_scale_c2852844d441
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:36.446533+00:00
-- url     : https://prove2.me/theorems/d2c2ce5c-68c5-5277-a508-0729df0909b8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational aeval scale c2852844d441: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational aeval scale c2852844d441
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational aeval scale c2852844d441 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational aeval scale c2852844d441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L65-L79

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_aeval_scale_c2852844d441 {d : K → ℕ} {g : MRing ι} (hg : IsMultiHomog g d) (lam : K → Ω) (z : (Σ k, ι k) → Ω) :
    aeval (fun p => lam p.1 * z p) g = (∏ k, lam k ^ d k) * aeval z g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerHeightsirational».«aeval_scale» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_aeval_scale_c2852844d441
