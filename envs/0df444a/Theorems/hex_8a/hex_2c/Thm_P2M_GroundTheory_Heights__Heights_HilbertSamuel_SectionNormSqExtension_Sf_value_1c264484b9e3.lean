-- Prove2me | Theorems.hex_8a.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_value_1c264484b9e3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_value_1c264484b9e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.587153+00:00
-- url     : https://prove2.me/theorems/8a2c1707-9264-5b6d-999c-4a25dca0aafa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf value 1c264484b9e3: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf value 1c264484b9e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf value 1c264484b9e3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension Sf value 1c264484b9e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L266-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L266-L290

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_value_1c264484b9e3 (hv : ∀ j, v j ∈ chartLat y A.a m)
    (he : ∀ c k, (e c k : ℤ) = d c k + m * A.a k) (hG : ∀ c j, IsMultiHomog (G c j) (e c))
    (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hF : ∀ p ∈ F, IsMultiHomog p.1 p.2 ∧ p.1 ∈ mCoordIdeal y)
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) :
    Sf d G A m F x = ∑ j, secNormAt y A m (v j) x ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«Sf_value» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_value_1c264484b9e3
