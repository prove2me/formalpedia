-- Prove2me | Theorems.hex_c6.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_whittakerZeroStatement
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.whittakerZeroStatement
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:08:47.723598+00:00
-- url     : https://prove2.me/theorems/c6963fac-8d9a-4d03-b13d-5ae346f9825e
-- title:
--   Capelli: whittaker Zero Statement
-- statement:
--   The Capelli construction uses the whittaker Zero Statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/WhittakerZeroStatement.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/WhittakerZeroStatement.lean#L39-L41

import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_22.hex_cd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Tensor
import Definitions.hex_b8.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliWhittakerZero
import Definitions.hex_4b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_WhittakerZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
universe u v

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.whittakerZeroStatement : WhittakerZeroStatement.{u, v} := by sorry
