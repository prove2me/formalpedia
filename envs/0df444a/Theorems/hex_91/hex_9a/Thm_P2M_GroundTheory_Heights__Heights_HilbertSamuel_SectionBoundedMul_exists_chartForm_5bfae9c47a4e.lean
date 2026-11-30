-- Prove2me | Theorems.hex_91.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_chartForm_5bfae9c47a4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_chartForm_5bfae9c47a4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:45.893416+00:00
-- url     : https://prove2.me/theorems/919ab808-e5da-5d45-84c0-06412f3e50d3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists chart Form 5bfae9c47a4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists chart Form 5bfae9c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists chart Form 5bfae9c47a4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists chart Form 5bfae9c47a4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L137-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L137-L159

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_chartForm_5bfae9c47a4e (y : (Σ k, ι k) → Ω) (a : K → ℤ) (n : ℕ) {s : Ω} (hs : s ∈ chartLat y a n)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ (N dg : K → ℕ) (g : MRing ι), IsMultiHomog g dg ∧ (∀ k, (dg k : ℤ) = N k + n * a k) ∧
      aeval y g = s * aeval y (chartMono c N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«exists_chartForm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_chartForm_5bfae9c47a4e
