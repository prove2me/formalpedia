-- Prove2me | Theorems.hex_59.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_shift_le_af0c6857b48c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_shift_le_af0c6857b48c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:12.099908+00:00
-- url     : https://prove2.me/theorems/59ad7f59-1073-5087-b594-b903bbb05111
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel finrank shift le af0c6857b48c: P2 M Ground Theory Heights  Heights Hilbert Samuel finrank shift le af0c6857b48c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel finrank shift le af0c6857b48c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel finrank shift le af0c6857b48c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionBound.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionBound.lean#L62-L75

import Mathlib
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_shift_le_af0c6857b48c (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : K → ℤ) (j : ℕ) :
    Module.finrank ℚ (chartLatQ y (b + fun _ => (j : ℤ)) 1) ≤ Module.finrank ℚ (chartLatQ y b 1) +
      ∑ i ∈ Finset.range j, Module.finrank ℚ (chartLatQ y (b + fun _ => ((i + 1 : ℕ) : ℤ)) 1 ⧸
        chartDivSec y c (b + fun _ => ((i + 1 : ℕ) : ℤ))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«finrank_shift_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_shift_le_af0c6857b48c
