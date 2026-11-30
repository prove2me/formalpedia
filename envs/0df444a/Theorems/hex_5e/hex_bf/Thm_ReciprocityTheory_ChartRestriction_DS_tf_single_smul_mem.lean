-- Prove2me | Theorems.hex_5e.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_tf_single_smul_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.tf_single_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:56:31.048804+00:00
-- url     : https://prove2.me/theorems/5ebf943f-d23e-5dcf-9151-b2012a6741c3
-- title:
--   DS: tf single smul mem
-- statement:
--   The DS construction uses the tf single smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L74-L80

import Definitions.hex_53.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaB
import Definitions.hex_44.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaD
import Definitions.hex_d7.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaE
import Definitions.hex_ca.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaG
import Definitions.hex_5f.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.tf_single_smul_mem {D : Submodule ℂ H} {S : Submodule ℂ D} (c : Fin n) (a : ℂ) {y : D} (hy : y ∈ S) :
    (Pi.single c (a • y) : Fin n → D) ∈ tensSub S := by sorry
