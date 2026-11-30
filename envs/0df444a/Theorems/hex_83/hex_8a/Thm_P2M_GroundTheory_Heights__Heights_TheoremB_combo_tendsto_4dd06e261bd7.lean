-- Prove2me | Theorems.hex_83.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_combo_tendsto_4dd06e261bd7
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_combo_tendsto_4dd06e261bd7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:31.554545+00:00
-- url     : https://prove2.me/theorems/838a8537-a464-5409-9dd4-4e01f38465ce
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B combo tendsto 4dd06e261bd7: P2 M Ground Theory Heights  Heights Theorem B combo tendsto 4dd06e261bd7
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B combo tendsto 4dd06e261bd7 construction uses the P2 M Ground Theory Heights  Heights Theorem B combo tendsto 4dd06e261bd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PLimitsExist.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PLimitsExist.lean#L40-L70

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_ce.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PLimitsExist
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
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_combo_tendsto_4dd06e261bd7 (h82 : HeightSumIdentity.Statement) (hsum : RestSummable.Statement)
    {d : IndexData} (S : EndSystem d) (hin : HeightIdentityInputs S) (B0 : ℕ)
    (F : XPoly d) (Q : ℕ → Fin d.f → XPoly d) (hQ : IsHomDecomp d F Q) :
    ∃ L : ℝ, Tendsto (fun B : ℕ => aB S B0 B * (shSum d F : ℝ) + bB S B0 B * (totSum d F : ℝ))
      atTop (𝓝 L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«combo_tendsto» := P2M_GroundTheory_Heights__Heights_TheoremB_combo_tendsto_4dd06e261bd7
