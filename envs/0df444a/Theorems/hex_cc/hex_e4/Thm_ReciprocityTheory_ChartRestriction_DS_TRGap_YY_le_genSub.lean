-- Prove2me | Theorems.hex_cc.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_YY_le_genSub
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.YY_le_genSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:47:30.809155+00:00
-- url     : https://prove2.me/theorems/cce49978-2b13-5a39-97b8-3cb3ecb24140
-- title:
--   TRGap: YY le gen Sub
-- statement:
--   The TRGap construction uses the YY le gen Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LayerLeGeneratedTensorFock.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LayerLeGeneratedTensorFock.lean#L89-L93

import Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
import Definitions.hex_7e.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ProjectionCommutesDerivedAction
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
variable {E : Fin n → Fin n → Module.End ℂ N} {V : Submodule ℂ N}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.YY_le_genSub (J : ℕ) : YY ε E V J ≤ tensFock (n := n) (genSub E V) ⊓ physicalSubspace ε := by sorry
