-- Prove2me | Theorems.hex_99.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_mul_243d79405564
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_mul_243d79405564
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:01:08.117126+00:00
-- url     : https://prove2.me/theorems/99e07de5-8cad-5792-b745-5951c5e78928
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val mul 243d79405564: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val mul 243d79405564
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val mul 243d79405564 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value val mul 243d79405564 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L174-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L174-L185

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_mul_243d79405564 {y : (Σ k, ι k) → Ω} {A : HermLine ι} {n m : ℕ} {s t st : Ω} (hs : s ∈ chartLat y A.a n)
    (ht : t ∈ chartLat y A.a m) (hst : st ∈ chartLat y A.a (n + m)) (he : st = s * t)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    val y A (n + m) st z = val y A n s z * val y A m t z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPointValue».«val_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_mul_243d79405564
