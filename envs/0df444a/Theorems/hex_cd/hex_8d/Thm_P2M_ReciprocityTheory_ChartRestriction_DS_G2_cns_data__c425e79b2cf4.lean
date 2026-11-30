-- Prove2me | Theorems.hex_cd.hex_8d.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_cns_data__c425e79b2cf4
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_G2_cns_data__c425e79b2cf4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T17:20:29.757266+00:00
-- url     : https://prove2.me/theorems/cd8dee9d-7178-52cd-a729-fdfde76cb98f
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS G2 cns data  c425e79b2cf4: P2 M Reciprocity Theory Chart Restriction DS G2 cns data  c425e79b2cf4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS G2 cns data  c425e79b2cf4 construction uses the P2 M Reciprocity Theory Chart Restriction DS G2 cns data  c425e79b2cf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ConsumerB.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ConsumerB.lean#L28-L32

import Definitions.hex_d3.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ConsumerA
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_40.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ConsumerB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
open MeasureTheory

theorem P2M_ReciprocityTheory_ChartRestriction_DS_G2_cns_data__c425e79b2cf4 {ε : Fin n → Bool} (hq : 1 ≤ S7.q0 ε) {lam : Fin n → ℝ} (hlam : S7.IsHCParam lam)
    {h : ℝ} (hh : GapAtLeast ε lam h) (hth : thrS ε < h) :
    ∃ (T : S7.KType ε (lowK ε lam)) (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)), cns_Ok ε lam T Ψ := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«G2».«cns_data'» := P2M_ReciprocityTheory_ChartRestriction_DS_G2_cns_data__c425e79b2cf4
