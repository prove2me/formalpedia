-- Prove2me | Theorems.hex_da.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_tfRdiag_tfPh
-- name    : ReciprocityTheory.ChartRestriction.DS.tfRdiag_tfPh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:56:38.037124+00:00
-- url     : https://prove2.me/theorems/da3eab24-4826-5f89-9c7d-e999c15c22e2
-- title:
--   DS: tf Rdiag tf Ph
-- statement:
--   The DS construction uses the tf Rdiag tf Ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L112-L119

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

theorem ReciprocityTheory.ChartRestriction.DS.tfRdiag_tfPh (dual : Bool) {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hσ : IsURepOn (UJset ε) σ) {h : Matrix (Fin n) (Fin n) ℂ} (hh : h ∈ UJset ε) (y : H) (ζ : Fin n → H) :
    tfRdiag ε h (tfPh dual ε σ y ζ) = tfPh dual ε σ y (tensGrp dual σ h ζ) := by sorry
