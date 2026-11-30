-- Prove2me | Theorems.hex_4b.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_psM_exp_pmat
-- name    : ReciprocityTheory.ChartRestriction.DS.psM_exp_pmat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:13:59.721402+00:00
-- url     : https://prove2.me/theorems/4bd7717c-0c28-5b7a-aaa9-9689153f2927
-- title:
--   DS: ps M exp pmat
-- statement:
--   The DS construction uses the ps M exp pmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FBridge.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FBridge.lean#L104-L109

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_d4.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Minors
import Definitions.hex_ee.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.psM_exp_pmat {ε : Fin n → Bool} {lam : Fin n → ℝ} {μ : Fin n → ℤ} (hμ : IsMu lam μ) {Λ : Fin n → ℝ}
    (T : KType ε Λ) (z : PCoord ε → ℂ) : psM T μ (NormedSpace.exp (pmat z)) = fF ε lam T (pmat z) := by sorry
