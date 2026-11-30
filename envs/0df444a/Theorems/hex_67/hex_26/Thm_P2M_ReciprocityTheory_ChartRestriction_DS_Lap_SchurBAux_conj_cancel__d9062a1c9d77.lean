-- Prove2me | Theorems.hex_67.hex_26.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_SchurBAux_conj_cancel__d9062a1c9d77
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_SchurBAux_conj_cancel__d9062a1c9d77
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:50.325411+00:00
-- url     : https://prove2.me/theorems/6726bb9d-694a-54db-a4de-6f702ab55f8d
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Schur BAux conj cancel  d9062a1c9d77: P2 M Reciprocity Theory Chart Restriction DS Lap Schur BAux conj cancel  d9062a1c9d77
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Schur BAux conj cancel  d9062a1c9d77 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Schur BAux conj cancel  d9062a1c9d77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/SchurB.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/SchurB.lean#L22-L25

import Definitions.hex_20.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_Groups
import Definitions.hex_8b.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarUniq
import Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_89.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.SchurBAux
open Formalism.QuantumDeterminants

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_SchurBAux_conj_cancel__d9062a1c9d77 {k r : ℕ} {P : Mat k r} (hd : IsUnit P.det) (g : Mat k r) :
    P * (P⁻¹ * g * P) * P⁻¹ = g := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«SchurBAux».«conj_cancel'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_SchurBAux_conj_cancel__d9062a1c9d77
