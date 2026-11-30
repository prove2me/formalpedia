-- Prove2me | Theorems.hex_c0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_isSmoothVolume_fs_2b9b084c66c4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_isSmoothVolume_fs_2b9b084c66c4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:58.79569+00:00
-- url     : https://prove2.me/theorems/c0fc1c42-3ec1-56fb-a883-71d695da8f2c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution is Smooth Volume fs 2b9b084c66c4: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution is Smooth Volume fs 2b9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution is Smooth Volume fs 2b9b084c66c4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Resolution is Smooth Volume fs 2b9b084c66c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseResolution.lean#L241-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseResolution.lean#L241-L256

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_a4.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveVolume
import Definitions.hex_38.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseResolution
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set
  GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseResolution
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_isSmoothVolume_fs_2b9b084c66c4 (D : ℕ) : IsSmoothVolume (projAtlas D) (fsMeasure D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseResolution».«isSmoothVolume_fs» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_isSmoothVolume_fs_2b9b084c66c4
