-- Prove2me | Theorems.hex_52.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_Lab_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.Lab_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:34:27.111214+00:00
-- url     : https://prove2.me/theorems/52774da2-1389-5b17-b2af-1344ffb6fd6c
-- title:
--   TRGap: Lab apply
-- statement:
--   The TRGap construction uses the Lab apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L106-L115

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.Lab_apply (a b : Fin n) (w : Fin n × Fin n → ℂ) (y : Fin n × Fin n) :
    Lab ε a b w y =
      (if ε a = true ∧ ε b = true ∧ y.1 = a ∧ ε y.2 = false then w (b, y.2) else 0) -
        (if ε a = false ∧ ε b = false ∧ y.2 = b ∧ ε y.1 = true then w (y.1, a) else 0) := by sorry
