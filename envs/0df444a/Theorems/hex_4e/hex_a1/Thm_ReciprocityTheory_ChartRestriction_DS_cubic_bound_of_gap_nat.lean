-- Prove2me | Theorems.hex_4e.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_cubic_bound_of_gap_nat
-- name    : ReciprocityTheory.ChartRestriction.DS.cubic_bound_of_gap_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:04:52.401129+00:00
-- url     : https://prove2.me/theorems/4ea1c3db-6c3a-48a6-85eb-c7ffae3a8d18
-- title:
--   DS: cubic bound of gap nat
-- statement:
--   The DS construction uses the cubic bound of gap nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefLocGap.lean#L116-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefLocGap.lean#L116-L129

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_b7.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLocGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open Formalism.MainNotions.CayleySignature

theorem ReciprocityTheory.ChartRestriction.DS.cubic_bound_of_gap_nat (n r t M : ℕ) (hM : M = n + (2 * r + 2) * t) (ht : n + 5 ≤ t) :
    96 * n ^ 2 * (r + 1) ≤ 2 * M ^ 3 := by sorry
