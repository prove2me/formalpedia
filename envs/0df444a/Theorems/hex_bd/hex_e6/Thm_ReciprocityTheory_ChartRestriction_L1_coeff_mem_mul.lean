-- Prove2me | Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_mem_mul
-- name    : ReciprocityTheory.ChartRestriction.L1.coeff_mem_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T22:06:42.843795+00:00
-- url     : https://prove2.me/theorems/bde626a1-a6a3-4937-a7da-9075f131e009
-- title:
--   L1: coeff mem mul
-- statement:
--   The L1 construction uses the coeff mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedProj.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedProj.lean#L42-L46

import Mathlib
import Definitions.hex_c4.hex_1b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProjA
import Definitions.hex_65.hex_03.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
variable {E : Type} [Field E]
variable (k : Subfield E)

theorem ReciprocityTheory.ChartRestriction.L1.coeff_mem_mul {S T : PowerSeries E} (hS : ∀ n, PowerSeries.coeff n S ∈ k)
    (hT : ∀ n, PowerSeries.coeff n T ∈ k) : ∀ n, PowerSeries.coeff n (S * T) ∈ k := by sorry
