-- Prove2me | Theorems.hex_56.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_rep_mul_8b106cacdc4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_rep_mul_8b106cacdc4e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:01:02.870985+00:00
-- url     : https://prove2.me/theorems/56c25f87-0b6e-5d42-8f9f-e0dad2d84f9c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value rep mul 8b106cacdc4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value rep mul 8b106cacdc4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value rep mul 8b106cacdc4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value rep mul 8b106cacdc4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L111-L121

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_rep_mul_8b106cacdc4e {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n m : ℕ} {s t : Ω} {g₁ h₁ g₂ h₂ : MRing ι}
    (r₁ : IsRep y a n s g₁ h₁) (r₂ : IsRep y a m t g₂ h₂) :
    IsRep y a (n + m) (s * t) (g₁ * g₂) (h₁ * h₂) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPointValue».«rep_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_rep_mul_8b106cacdc4e
