-- Prove2me | Theorems.hex_61.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:46.542101+00:00
-- url     : https://prove2.me/theorems/613ffa23-c1d4-53ef-ab09-782cda2fb922
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog mul 54a3e4a2e43a: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog mul 54a3e4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog mul 54a3e4a2e43a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog mul 54a3e4a2e43a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L17-L23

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a {g h : MRing ι} {a b : K → ℕ} (hg : IsMultiHomog g a)
    (hh : IsMultiHomog h b) : IsMultiHomog (g * h) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a
