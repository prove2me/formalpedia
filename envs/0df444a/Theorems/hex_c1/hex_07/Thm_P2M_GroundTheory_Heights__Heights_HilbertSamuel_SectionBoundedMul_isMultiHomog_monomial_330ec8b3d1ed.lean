-- Prove2me | Theorems.hex_c1.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_monomial_330ec8b3d1ed
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_monomial_330ec8b3d1ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:47.580989+00:00
-- url     : https://prove2.me/theorems/c107133c-e293-54cd-87ad-4c222ef3deeb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog monomial 330ec8b3d1ed: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog monom
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog monomial 330ec8b3d1ed construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog monomial 330ec8b3d1ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L37-L41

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_monomial_330ec8b3d1ed (e : (Σ k, ι k) →₀ ℕ) (r : ℤ) :
    IsMultiHomog (monomial e r : MRing ι) (fun k => ∑ i, e ⟨k, i⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«isMultiHomog_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_monomial_330ec8b3d1ed
