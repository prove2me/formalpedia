-- Prove2me | Theorems.hex_77.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_fsH_1caf3ab8f1df
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_fsH_1caf3ab8f1df
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:42.004518+00:00
-- url     : https://prove2.me/theorems/7731ceaf-7dcc-5260-9e20-a538a58756f5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen fs H 1caf3ab8f1df: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen fs H 1caf3ab8f1df
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen fs H 1caf3ab8f1df construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist small Gen fs H 1caf3ab8f1df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L175-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L175-L214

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_fsH_1caf3ab8f1df (y : (Σ k, ι k) → Ω) : SmallGen y (fsH ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«smallGen_fsH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_fsH_1caf3ab8f1df
