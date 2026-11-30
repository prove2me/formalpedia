-- Prove2me | Theorems.hex_c7.hex_8c.Thm_ReciprocityTheory_ChartRestriction_L1_CardG_co_spec
-- name    : ReciprocityTheory.ChartRestriction.L1.CardG.co_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:45:32.871802+00:00
-- url     : https://prove2.me/theorems/c78ce985-042c-46ec-b880-08584a815a0c
-- title:
--   Card G: co spec
-- statement:
--   The Card G construction uses the co spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedCardG.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedCardG.lean#L100-L103

import Mathlib
import Definitions.hex_d5.hex_93.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedHalf
import Definitions.hex_cf.hex_b1.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_MulStableIntegral
import Definitions.hex_2f.hex_20.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedCardG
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
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open ReciprocityTheory.ChartRestriction.L1.CardG

theorem ReciprocityTheory.ChartRestriction.L1.CardG.co_spec (L : PeriodPair) {z : ℂ} (h : z ∈ L.lattice) :
    ((co L z).1 : ℂ) * L.ω₁ + ((co L z).2 : ℂ) * L.ω₂ = z := by sorry
