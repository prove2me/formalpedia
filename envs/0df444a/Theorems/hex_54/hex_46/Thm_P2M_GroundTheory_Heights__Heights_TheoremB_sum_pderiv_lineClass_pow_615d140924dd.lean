-- Prove2me | Theorems.hex_54.hex_46.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sum_pderiv_lineClass_pow_615d140924dd
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_sum_pderiv_lineClass_pow_615d140924dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:01.126737+00:00
-- url     : https://prove2.me/theorems/5446ee30-7817-5c7e-a573-d76c8349cef3
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B sum pderiv line Class pow 615d140924dd: P2 M Ground Theory Heights  Heights Theorem B sum pderiv line Class pow 615d140924dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B sum pderiv line Class pow 615d140924dd construction uses the P2 M Ground Theory Heights  Heights Theorem B sum pderiv line Class pow 615d140924dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotOfPower.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotOfPower.lean#L17-L24

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_sum_pderiv_lineClass_pow_615d140924dd (d : IndexData) (τ : Fin d.f) (u : Idx d → ℚ) :
    ∑ i : Fin d.N, pderiv (τ, i) (lineClass d u ^ (d.D + 1)) =
      C (-((d.D + 1 : ℕ) : ℚ) * ∑ i : Fin d.N, u (τ, i)) * lineClass d u ^ d.D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«sum_pderiv_lineClass_pow» := P2M_GroundTheory_Heights__Heights_TheoremB_sum_pderiv_lineClass_pow_615d140924dd
