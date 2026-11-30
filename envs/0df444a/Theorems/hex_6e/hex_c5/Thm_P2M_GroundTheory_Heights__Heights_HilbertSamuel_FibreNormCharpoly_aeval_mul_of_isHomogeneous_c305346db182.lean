-- Prove2me | Theorems.hex_6e.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_aeval_mul_of_isHomogeneous_c305346db182
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_aeval_mul_of_isHomogeneous_c305346db182
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:48.591285+00:00
-- url     : https://prove2.me/theorems/6ec5d704-7d56-5802-b0d9-5d0baa7a8dd6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly aeval mul of is Homogeneous c305346db182: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly aeval mul of is
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly aeval mul of is Homogeneous c305346db182 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly aeval mul of is Homogeneous c305346db182 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L13-L26

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormCharpoly

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_aeval_mul_of_isHomogeneous_c305346db182 {σ' Ω : Type*} [Field Ω] [CharZero Ω] {p : MvPolynomial σ' ℚ} {d : ℕ}
    (hp : p.IsHomogeneous d) (μ : Ω) (f : σ' → Ω) :
    aeval (fun j => μ * f j) p = μ ^ d * aeval f p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormCharpoly».«aeval_mul_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_aeval_mul_of_isHomogeneous_c305346db182
