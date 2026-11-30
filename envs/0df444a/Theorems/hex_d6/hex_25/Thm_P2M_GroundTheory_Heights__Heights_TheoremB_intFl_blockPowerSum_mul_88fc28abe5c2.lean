-- Prove2me | Theorems.hex_d6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPowerSum_mul_88fc28abe5c2
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPowerSum_mul_88fc28abe5c2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:54:34.742886+00:00
-- url     : https://prove2.me/theorems/d625592d-5faf-4629-becd-f5620e5e8ead
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B int Fl block Power Sum mul 88fc28abe5c2: P2 M Ground Theory Heights  Heights Theorem B int Fl block Power Sum mul 88fc28abe5c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B int Fl block Power Sum mul 88fc28abe5c2 construction uses the P2 M Ground Theory Heights  Heights Theorem B int Fl block Power Sum mul 88fc28abe5c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShFormula.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShFormula.lean#L27-L31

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPowerSum_mul_88fc28abe5c2 (d : IndexData) (k : ℕ) (σ : Fin d.f) (G : XPoly d)
    (hk1 : 1 ≤ k) (hkN : k ≤ d.N) :
    intFl d (RestTerms.blockPowerSum d.f d.N k σ * G) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«intFl_blockPowerSum_mul» := P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPowerSum_mul_88fc28abe5c2
