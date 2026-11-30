-- Prove2me | Theorems.hex_54.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_eq_434ce352ae69
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_eq_434ce352ae69
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:01.396247+00:00
-- url     : https://prove2.me/theorems/54ea2294-3c47-598e-bb3d-d470aa0ebcbc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing eq 434ce352ae69: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing eq 434ce352ae69
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing eq 434ce352ae69 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing eq 434ce352ae69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L23-L52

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_eq_434ce352ae69 (W : Weight L) (n : ℕ) {s t : Fin A.n → X → ℂ} (hs : s ∈ L.sections n)
    (ht : t ∈ L.sections n) (j : Fin A.n) {x : X} (hx : x ∈ (A.chart j).source) :
    pairing W n s t x = conj (s j x) * t j x * ((Real.exp (-(n : ℝ) * W.φ j x) : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«pairing_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_eq_434ce352ae69
