-- Prove2me | Theorems.hex_57.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_one_mem_chartLat_f453aa7d055e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_one_mem_chartLat_f453aa7d055e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:00:51.423952+00:00
-- url     : https://prove2.me/theorems/5799ca0a-d77c-5918-a075-a06860c4234e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese one mem chart Lat f453aa7d055e: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese one mem chart Lat f453aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese one mem chart Lat f453aa7d055e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese one mem chart Lat f453aa7d055e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L37-L39

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_one_mem_chartLat_f453aa7d055e (y : (Σ k, ι k) → Ω) (a : K → ℤ) : (1 : Ω) ∈ chartLat y a 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«one_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_one_mem_chartLat_f453aa7d055e
