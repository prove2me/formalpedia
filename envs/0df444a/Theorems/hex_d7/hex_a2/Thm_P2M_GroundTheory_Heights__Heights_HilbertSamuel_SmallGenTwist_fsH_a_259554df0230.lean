-- Prove2me | Theorems.hex_d7.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_fsH_a_259554df0230
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_fsH_a_259554df0230
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:23:37.185873+00:00
-- url     : https://prove2.me/theorems/d7a2bedf-b028-53cf-aa7b-6a44f7c2f35d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist fs H a 259554df0230: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist fs H a 259554df0230
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist fs H a 259554df0230 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist fs H a 259554df0230 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L171-L173

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_fsH_a_259554df0230 [∀ k, Fintype (ι k)] : (fsH ι).a = fun _ => 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«fsH_a» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_fsH_a_259554df0230
