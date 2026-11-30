-- Prove2me | Theorems.hex_b8.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_continuousAt_of_chart_8d4dd74554c6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_continuousAt_of_chart_8d4dd74554c6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:40.798862+00:00
-- url     : https://prove2.me/theorems/b8920760-77aa-5669-a2d1-7109142b6663
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing continuous At of chart 8d4dd74554c6: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing continuous At of chart 8d4dd7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing continuous At of chart 8d4dd74554c6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing continuous At of chart 8d4dd74554c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L60-L72

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_continuousAt_of_chart_8d4dd74554c6 {β : Type*} [TopologicalSpace β] {f : X → β} (j : Fin A.n)
    (hf : ContinuousOn (f ∘ (A.chart j).symm)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart j).source))
    {x : X} (hx : x ∈ (A.chart j).source) : ContinuousAt f x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«continuousAt_of_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_continuousAt_of_chart_8d4dd74554c6
