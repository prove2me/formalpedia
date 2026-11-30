-- Prove2me | Theorems.hex_5a.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_cf_zsmul_84a2d79b925d
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_Comb_cf_zsmul_84a2d79b925d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T18:19:37.890672+00:00
-- url     : https://prove2.me/theorems/5a0a29fd-ffe1-48ea-9ecb-05f747c3ac5c
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Comb cf zsmul 84a2d79b925d: P2 M Ground Theory Heights  Heights Rest Terms Comb cf zsmul 84a2d79b925d
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Comb cf zsmul 84a2d79b925d construction uses the P2 M Ground Theory Heights  Heights Rest Terms Comb cf zsmul 84a2d79b925d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/AltCoeff.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/AltCoeff.lean#L100-L102

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_04.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VandermondeOfEqDet
import Definitions.hex_35.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AltCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms GroundTheory.Heights₂.Heights.RestTerms.Comb
open MvPolynomial Finset Equiv
noncomputable section
variable {m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_RestTerms_Comb_cf_zsmul_84a2d79b925d (v : Fin m → ℕ) (z : ℤ) (P : MvPolynomial (Fin m) ℚ) :
    cf v (z • P) = z * cf v P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«Comb».«cf_zsmul» := P2M_GroundTheory_Heights__Heights_RestTerms_Comb_cf_zsmul_84a2d79b925d
