-- Prove2me | Theorems.hex_9d.hex_cc.Thm_Deduction_measurable_Gchi_floor
-- name    : Deduction.measurable_Gchi_floor
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:35:11.168232+00:00
-- url     : https://prove2.me/theorems/9dcc5e2f-15cd-4da4-b57c-a3e21f9a4dce
-- title:
--   Deduction: measurable Gchi floor
-- statement:
--   The Deduction construction uses the measurable Gchi floor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/measurableGchi.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/measurableGchi.lean#L9-L13

import Definitions.hex_d9.hex_2f.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauZeroFreeCriterion
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_measurableGchi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Deduction

theorem Deduction.measurable_Gchi_floor (g : ℕ → ℝ → ℂ) (hg : ∀ k, Measurable (g k)) :
    Measurable (fun y : ℝ => g ⌊y⌋₊ y) := by sorry
