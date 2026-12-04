-- Prove2me | Theorems.hex_8b.hex_fb.Thm_GroundTheory_PAdicHodge_SenTateChar_integral_eq_sum_of_eq_ceil
-- name    : GroundTheory.PAdicHodge.SenTateChar.integral_eq_sum_of_eq_ceil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:24.194689+00:00
-- url     : https://prove2.me/theorems/8bfbb579-7a5d-56cc-b3f0-0cd232f82293
-- title:
--   Sen Tate Char: integral eq sum of eq ceil
-- statement:
--   The Sen Tate Char construction uses the integral eq sum of eq ceil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L159-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L159-L183

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem GroundTheory.PAdicHodge.SenTateChar.integral_eq_sum_of_eq_ceil {f : ℝ → ℝ} (hf : ∀ w, f w = f (⌈w⌉ : ℝ))
    (hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b) (N : ℕ) :
    ∫ w in (0 : ℝ)..N, f w = ∑ j ∈ Finset.Ioc 0 N, f j := by sorry
