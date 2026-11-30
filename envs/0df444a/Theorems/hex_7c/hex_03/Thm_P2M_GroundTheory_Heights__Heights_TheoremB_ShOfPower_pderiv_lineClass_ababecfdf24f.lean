-- Prove2me | Theorems.hex_7c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_ababecfdf24f
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_ababecfdf24f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:54:37.936886+00:00
-- url     : https://prove2.me/theorems/7c035e69-a58d-59e4-8952-bd44f8e3c0b4
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class ababecfdf24f: P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class ababecfdf24f
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class ababecfdf24f construction uses the P2 M Ground Theory Heights  Heights Theorem B Sh Of Power pderiv line Class ababecfdf24f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShOfPower.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShOfPower.lean#L11-L21

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_ababecfdf24f (d : IndexData) (u : Idx d → ℚ) (p : Idx d) :
    pderiv p (lineClass d u) = C (-u p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«ShOfPower».«pderiv_lineClass» := P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_ababecfdf24f
