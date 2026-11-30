-- Prove2me | Theorems.hex_76.hex_28.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_eq_025607309fe9
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_eq_025607309fe9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:19.84002+00:00
-- url     : https://prove2.me/theorems/76287269-af06-5d3f-afcb-784777d93d83
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B deg Poly eq 025607309fe9: P2 M Ground Theory Heights  Heights Theorem B deg Poly eq 025607309fe9
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B deg Poly eq 025607309fe9 construction uses the P2 M Ground Theory Heights  Heights Theorem B deg Poly eq 025607309fe9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L63-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PCFlPos.lean#L63-L90

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_48.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCFlPos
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_eq_025607309fe9 (d : IndexData) :
    degPoly d = C (((d.D).factorial : ℚ) / (∏ i : Fin d.N, ((i : ℕ).factorial : ℚ)) ^ d.f) *
      RestTerms.blockVandermonde d.f d.N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«degPoly_eq» := P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_eq_025607309fe9
