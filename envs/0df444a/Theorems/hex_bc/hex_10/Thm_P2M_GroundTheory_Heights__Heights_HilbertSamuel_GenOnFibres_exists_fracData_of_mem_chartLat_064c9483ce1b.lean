-- Prove2me | Theorems.hex_bc.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartLat_064c9483ce1b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartLat_064c9483ce1b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:19.11023+00:00
-- url     : https://prove2.me/theorems/bc1095d7-35fb-5515-84e3-4b6edf7aefed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of mem chart Lat 064c9483ce1b: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of me
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of mem chart Lat 064c9483ce1b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres exists frac Data of mem chart Lat 064c9483ce1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L178-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L178-L183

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartLat_064c9483ce1b {a : K → ℤ} {s : Ω} (hs : s ∈ chartLat y a 1) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : ∃ e F, FracData y c s a e F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«exists_fracData_of_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartLat_064c9483ce1b
