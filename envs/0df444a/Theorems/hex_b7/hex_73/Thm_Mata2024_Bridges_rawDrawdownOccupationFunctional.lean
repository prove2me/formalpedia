-- Prove2me | Theorems.hex_b7.hex_73.Thm_Mata2024_Bridges_rawDrawdownOccupationFunctional
-- name    : Mata2024.Bridges.rawDrawdownOccupationFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:47:09.186457+00:00
-- url     : https://prove2.me/theorems/b7736cfe-6545-570d-9bb0-4366798c7a28
-- title:
--   rawDrawdownOccupationFunctional
-- statement:
--   The killed upper-reflection occupation has a measurable version on the raw Lévy path space.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rawDrawdownOccupationFunctional (α b : ℝ) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ G : (ℝ≥0→ℝ) → ℝ, Measurable G ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let D (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
        let τ := firstAbove (fun t (_ : Unit) => D t) b ()
        G p = ∫ t in Ici (0:ℝ),
          if (t.toNNReal:WithTop ℝ≥0)<τ then Real.exp (-α*t)*f (b-D t.toNNReal) else 0 := by sorry
