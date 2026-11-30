-- Prove2me | Theorems.hex_5e.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_frameAB_minor
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_frameAB_minor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:22.559257+00:00
-- url     : https://prove2.me/theorems/5ec5ebbf-73ea-5e78-85b0-43f9bde1ced4
-- title:
--   Eval C: cminor frame AB minor
-- statement:
--   The Eval C construction uses the cminor frame AB minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L29-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L29-L77

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_frameAB_minor {m : ℕ} (E : Fin (m + 1) → Fin (m + 1) → 𝒰) (hE : GlRelR E)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hAB : A * B = 1) (a b : Fin (m + 1)) (x : ℂ) :
    cminor (frameAB A B E) a.succAbove b.succAbove x = ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
      ((A.submatrix a.succAbove c.succAbove).det * (B.submatrix d.succAbove b.succAbove).det) •
        cminor E c.succAbove d.succAbove x := by sorry
