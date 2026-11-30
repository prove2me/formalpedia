-- Prove2me | Theorems.hex_b9.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_nonneg_e4958ac90fb5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_nonneg_e4958ac90fb5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:01.667304+00:00
-- url     : https://prove2.me/theorems/b96b3a68-a952-5465-bf9f-ede2f552f9b4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric nonneg e4958ac90fb5: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric nonneg e4958ac90fb5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric nonneg e4958ac90fb5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric nonneg e4958ac90fb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L69-L70

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_53.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIMultilin
import Definitions.hex_3f.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseTop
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_nonneg_e4958ac90fb5 (D : ℕ) (u : Ix (Veronese.Idx D) → ℂ) : 0 ≤ (Veronese.metric D).ρ u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseTop».«metric_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_nonneg_e4958ac90fb5
