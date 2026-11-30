-- Prove2me | Theorems.hex_9c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_exists_chart_151fd5a46fe0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_exists_chart_151fd5a46fe0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:45.098599+00:00
-- url     : https://prove2.me/theorems/9c47e117-f903-503b-a322-9b4a7788342d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift exists chart 151fd5a46fe0: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift exists chart 151fd5a46fe0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift exists chart 151fd5a46fe0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Shift exists chart 151fd5a46fe0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialShift.lean#L17-L23

import Mathlib
import Definitions.hex_d7.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMonomialShift
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_ad.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_exists_chart_151fd5a46fe0 {y : (Σ k, ι k) → Ω} {d : ℕ} (hY : IsArithVar (mCoordIdeal y) d) :
    ∃ c : ∀ k, ι k, ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialShift».«exists_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialShift_exists_chart_151fd5a46fe0
