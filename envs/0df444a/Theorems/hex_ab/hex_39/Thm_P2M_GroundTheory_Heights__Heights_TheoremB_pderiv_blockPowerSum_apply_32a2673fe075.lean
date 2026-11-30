-- Prove2me | Theorems.hex_ab.hex_39.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_blockPowerSum_apply_32a2673fe075
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_blockPowerSum_apply_32a2673fe075
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:24.7109+00:00
-- url     : https://prove2.me/theorems/ab3940f3-6fa6-459c-9272-459c770e1ef4
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B pderiv block Power Sum apply 32a2673fe075: P2 M Ground Theory Heights  Heights Theorem B pderiv block Power Sum apply 32a2673fe075
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B pderiv block Power Sum apply 32a2673fe075 construction uses the P2 M Ground Theory Heights  Heights Theorem B pderiv block Power Sum apply 32a2673fe075 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShFormula.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShFormula.lean#L12-L25

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c5.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AntisymmetrizeBlockVandermondeOf
import Definitions.hex_a6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShFormula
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_blockPowerSum_apply_32a2673fe075 (d : IndexData) (k : ℕ) (σ τ : Fin d.f) (i : Fin d.N) :
    pderiv (τ, i) (RestTerms.blockPowerSum d.f d.N k σ : XPoly d) =
      if σ = τ then (k : XPoly d) * X (τ, i) ^ (k - 1) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«pderiv_blockPowerSum_apply» := P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_blockPowerSum_apply_32a2673fe075
