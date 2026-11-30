-- Prove2me | Theorems.hex_9c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_bergman_eq_sum_920a499c1a87
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_bergman_eq_sum_920a499c1a87
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:14.42469+00:00
-- url     : https://prove2.me/theorems/9c8bdfd4-451b-5201-8adf-3df137a19c1b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable bergman eq sum 920a499c1a87: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable bergman eq sum 920a499c1a87
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable bergman eq sum 920a499c1a87 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Integrable bergman eq sum 920a499c1a87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanIntegrable.lean#L109-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanIntegrable.lean#L109-L166

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M SectionPairing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable (V : Submodule ℂ (Fin A.n → X → ℂ))
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (W : Weight L) (dV : SmoothVolume A) (n : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_bergman_eq_sum_920a499c1a87 (hV : V ≤ L.sections n) [FiniteDimensional ℂ V] :
    ∃ (m : ℕ) (u : Fin m → Fin A.n → X → ℂ), (∀ i, u i ∈ V) ∧
      ∀ x, bergman W dV V n x = ∑ i, ptNormSq W n (u i) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanIntegrable».«bergman_eq_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_bergman_eq_sum_920a499c1a87
