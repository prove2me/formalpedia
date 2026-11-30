-- Prove2me | Theorems.hex_9c.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartRingZ_c22acaddc77c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartRingZ_c22acaddc77c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:15:49.888918+00:00
-- url     : https://prove2.me/theorems/9cf7a800-166b-472f-a1f9-d2d0edc6890c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of mem chart Ring Z c22acaddc77c: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of mem chart Ring Z c22acaddc77c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of mem chart Ring Z c22acaddc77c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L119-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L119-L156

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartRingZ_c22acaddc77c (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Ω}
    (hs : s ∈ chartRingZ y c) : ∃ e F, FracData y c s 0 e F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«exists_fracData_of_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartRingZ_c22acaddc77c
