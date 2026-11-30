-- Prove2me | Theorems.hex_a1.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_haar_polar_le
-- name    : ReciprocityTheory.ChartRestriction.DS.S7.haar_polar_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:45:12.44336+00:00
-- url     : https://prove2.me/theorems/a1c75f3b-902e-5586-8e25-33a876a4673b
-- title:
--   S7: haar polar le
-- statement:
--   The S7 construction uses the haar polar le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/HaarPolar.lean#L135-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/HaarPolar.lean#L135-L190

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.S7.haar_polar_le (ε : Fin n → Bool) (hq : 1 ≤ q0 ε) (ν : Measure (UJ ε)) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : UJ ε → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂ν ≤
        C * ∫⁻ B : Pt ε → Qt ε → ℂ,
          (∫⁻ k, f (toUJ ε (toMK k * NormedSpace.exp (pOfB ε B))) ∂(muK ε)) *
            ENNReal.ofReal (Real.exp (n * Real.sqrt (2 * q0 ε) * Real.sqrt (hs (pOfB ε B)))) := by sorry
