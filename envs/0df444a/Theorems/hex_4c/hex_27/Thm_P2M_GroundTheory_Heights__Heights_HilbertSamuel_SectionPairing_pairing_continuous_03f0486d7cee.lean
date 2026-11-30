-- Prove2me | Theorems.hex_4c.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_continuous_03f0486d7cee
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_continuous_03f0486d7cee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:59.054385+00:00
-- url     : https://prove2.me/theorems/4c2745f0-a43c-56a1-86a8-42fce1a7762a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing continuous 03f0486d7cee: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing continuous 03f0486d7cee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing continuous 03f0486d7cee construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing continuous 03f0486d7cee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L74-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L74-L90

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_continuous_03f0486d7cee (W : Weight L) (n : ℕ) {s t : Fin A.n → X → ℂ}
    (hs : s ∈ L.sections n) (ht : t ∈ L.sections n) : Continuous (pairing W n s t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«pairing_continuous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_continuous_03f0486d7cee
