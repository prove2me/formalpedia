-- Prove2me | Theorems.hex_b5.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_heightLowerBound_5b9eecbc90b5
-- name    : P2M_GroundTheory_Heights__Heights_heightLowerBound_5b9eecbc90b5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:24.628654+00:00
-- url     : https://prove2.me/theorems/b57cc28a-6fc4-5cdb-8ea8-88c0ea0ef668
-- title:
--   P2 M Ground Theory Heights  Heights height Lower Bound 5b9eecbc90b5: P2 M Ground Theory Heights  Heights height Lower Bound 5b9eecbc90b5
-- statement:
--   The P2 M Ground Theory Heights  Heights height Lower Bound 5b9eecbc90b5 construction uses the P2 M Ground Theory Heights  Heights height Lower Bound 5b9eecbc90b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L257-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L257-L260

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_heightLowerBound_5b9eecbc90b5 : HeightLowerBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«heightLowerBound» := P2M_GroundTheory_Heights__Heights_heightLowerBound_5b9eecbc90b5
