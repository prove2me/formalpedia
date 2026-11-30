-- Prove2me | Theorems.hex_63.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_aeval_monomial_one_85a450e93aa5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_aeval_monomial_one_85a450e93aa5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:35.170419+00:00
-- url     : https://prove2.me/theorems/637c8200-2180-4c6f-a23e-cc207f102f87
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound aeval monomial one 85a450e93aa5: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound aeval monomial one 85a450e93a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound aeval monomial one 85a450e93aa5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound aeval monomial one 85a450e93aa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L33-L36

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_aeval_monomial_one_85a450e93aa5 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (μ : (Σ k, ι k) →₀ ℕ) :
    aeval y (monomial μ (1 : R)) = ∏ p, y p ^ μ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«aeval_monomial_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_aeval_monomial_one_85a450e93aa5
