-- Prove2me | Theorems.hex_b2.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gamma_formula
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.gamma_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:20.60316+00:00
-- url     : https://prove2.me/theorems/b237dcb4-12c5-5330-9bed-6d3ed1fbc6cb
-- title:
--   Lap: gamma formula
-- statement:
--   The Lap construction uses the gamma formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SumGammaNnMinus.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SumGammaNnMinus.lean#L31-L52

import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
import Definitions.hex_5c.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMF
import Definitions.hex_2a.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SumGammaNnMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.Lap.gamma_formula {k r : ℕ} (P : Mat k r) (z : Fin (2 * r + k + 1) → ℂ)
    (hTz : 0 < Formalism.QuantumDeterminants.Tz k r z) (g g₀ : Mat k r) (hg₀ : Formalism.MainNotions.S.IsFrameW k r z g₀)
    (hd : IsUnit g₀.det) (hPd : IsUnit P.det) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ d, (P *ᵥ (g⁻¹ *ᵥ xOne k r z)) d =
      c₀ * (g₀⁻¹ * g * P⁻¹)⁻¹ d (if r = 0 then Fin.last _ else 0) := by sorry
