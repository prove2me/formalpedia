-- Prove2me | Theorems.hex_65.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_continuousOn_f3a6b1f1a0b8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_continuousOn_f3a6b1f1a0b8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:01:08.13037+00:00
-- url     : https://prove2.me/theorems/65b336d5-b0b9-5781-a4c4-d4a2c2e4634a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val continuous On f3a6b1f1a0b8: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val continuous On f3a6b1f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val continuous On f3a6b1f1a0b8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val continuous On f3a6b1f1a0b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L137-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L137-L155

import Mathlib
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_continuousOn_f3a6b1f1a0b8 {y : (Σ k, ι k) → Ω} {A : HermLine ι}
    (hA : ContinuousOn A.h {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}) {n : ℕ} {s : Ω} (hs : s ∈ chartLat y A.a n) :
    ContinuousOn (val y A n s) (mcPts (mCoordIdeal y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPointValue».«val_continuousOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_continuousOn_f3a6b1f1a0b8
