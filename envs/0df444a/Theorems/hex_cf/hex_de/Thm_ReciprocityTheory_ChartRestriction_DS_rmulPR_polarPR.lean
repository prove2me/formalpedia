-- Prove2me | Theorems.hex_cf.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_rmulPR_polarPR
-- name    : ReciprocityTheory.ChartRestriction.DS.rmulPR_polarPR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:13:11.950905+00:00
-- url     : https://prove2.me/theorems/cfde83fc-423d-5f6c-9513-4310cd24e4f2
-- title:
--   DS: rmul PR polar PR
-- statement:
--   The DS construction uses the rmul PR polar PR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarRight.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarRight.lean#L30-L52

import Definitions.hex_15.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CorePInvInUJ
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_c8.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarRight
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.rmulPR_polarPR {ε : Fin n → Bool} {G : Matrix (Fin n) (Fin n) ℂ} (hG : inUJ ε G)
    (z : PCoord ε → ℂ) : ∃ k' : KG ε, ∀ k : KG ε,
      rmulPR G (polarPR (k, z)) = polarPR (k * k', actR G z) := by sorry
