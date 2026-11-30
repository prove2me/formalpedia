-- Prove2me | Theorems.hex_95.hex_6b.Thm_ReciprocityTheory_ChartRestriction_L1_le_one_of_prod_max_le_one
-- name    : ReciprocityTheory.ChartRestriction.L1.le_one_of_prod_max_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:16.362744+00:00
-- url     : https://prove2.me/theorems/956b312c-b9bd-5676-9f40-8c5bafa6e5b1
-- title:
--   L1: le one of prod max le one
-- statement:
--   The L1 construction uses the le one of prod max le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgTorInt.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgTorInt.lean#L14-L22

import Mathlib
import Definitions.hex_4d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgIsoU
import Definitions.hex_0c.hex_65.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgGauss
import Definitions.hex_bc.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgMulN
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
import Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1

theorem ReciprocityTheory.ChartRestriction.L1.le_one_of_prod_max_le_one {α : Type} (S : Finset α) (f : α → ℝ)
    (h : ∏ P ∈ S, max 1 (f P) ≤ 1) (Q : α) (hQ : Q ∈ S) : f Q ≤ 1 := by sorry
