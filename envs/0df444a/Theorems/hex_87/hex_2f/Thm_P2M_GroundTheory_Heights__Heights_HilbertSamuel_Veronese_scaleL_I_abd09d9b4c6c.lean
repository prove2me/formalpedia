-- Prove2me | Theorems.hex_87.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_scaleL_I_abd09d9b4c6c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_scaleL_I_abd09d9b4c6c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:54.628836+00:00
-- url     : https://prove2.me/theorems/872fee97-07cb-5f72-be94-3d9b7ceb65b6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese scale L I abd09d9b4c6c: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese scale L I abd09d9b4c6c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese scale L I abd09d9b4c6c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese scale L I abd09d9b4c6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseSemipos.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseSemipos.lean#L54-L55

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_a5.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseSemipos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_scaleL_I_abd09d9b4c6c (D : ℕ) (w : Ix (Idx D) → ℂ) : scaleL D (Complex.I • w) = Complex.I • scaleL D w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Veronese».«scaleL_I» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_scaleL_I_abd09d9b4c6c
