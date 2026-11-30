-- Prove2me | Theorems.hex_9d.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_isOpen_blockNonzero_994756b783b3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_isOpen_blockNonzero_994756b783b3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:44.330362+00:00
-- url     : https://prove2.me/theorems/9df6963c-1885-562c-b78b-c9ad40920e83
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup is Open block Nonzero 994756b783b3: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup is Open
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup is Open block Nonzero 994756b783b3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup is Open block Nonzero 994756b783b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L69-L72

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_1c.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionImageSup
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
omit [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_isOpen_blockNonzero_994756b783b3 : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionImageSup».«isOpen_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_isOpen_blockNonzero_994756b783b3
