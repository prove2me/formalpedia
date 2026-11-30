-- Prove2me | Theorems.hex_74.hex_98.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_inG_casGen__19d777a54f4e
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_inG_casGen__19d777a54f4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:34:00.25794+00:00
-- url     : https://prove2.me/theorems/74980c95-2bbe-527c-82de-0df04dd51384
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS in G cas Gen  19d777a54f4e: P2 M Reciprocity Theory Chart Restriction DS in G cas Gen  19d777a54f4e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS in G cas Gen  19d777a54f4e construction uses the P2 M Reciprocity Theory Chart Restriction DS in G cas Gen  19d777a54f4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/VNormSqLowKSubRootLt.lean#L217-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/VNormSqLowKSubRootLt.lean#L217-L226

import Definitions.hex_d1.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeKType
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_b1.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_VogDrop
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_inG_casGen__19d777a54f4e (ε : Fin n → Bool) (p : Fin n × Fin n) : inG ε (casGen ε p) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«inG_casGen'» := P2M_ReciprocityTheory_ChartRestriction_DS_inG_casGen__19d777a54f4e
