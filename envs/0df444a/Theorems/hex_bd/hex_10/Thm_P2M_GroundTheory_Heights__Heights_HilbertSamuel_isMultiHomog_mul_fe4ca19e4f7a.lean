-- Prove2me | Theorems.hex_bd.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_mul_fe4ca19e4f7a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_mul_fe4ca19e4f7a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:00.194224+00:00
-- url     : https://prove2.me/theorems/bd10fa3e-6104-514c-a018-0fdb491e39e6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog mul fe4ca19e4f7a: P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog mul fe4ca19e4f7a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog mul fe4ca19e4f7a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Multi Homog mul fe4ca19e4f7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L48-L53

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_54.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfIntegralMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter NumberField Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_mul_fe4ca19e4f7a {f g : MRing ι} {df dg : K → ℕ} (hf : IsMultiHomog f df)
    (hg : IsMultiHomog g dg) : IsMultiHomog (f * g) (df + dg) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMultiHomog_mul_fe4ca19e4f7a
