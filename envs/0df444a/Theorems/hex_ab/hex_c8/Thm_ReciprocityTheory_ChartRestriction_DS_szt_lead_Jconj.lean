-- Prove2me | Theorems.hex_ab.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_szt_lead_Jconj
-- name    : ReciprocityTheory.ChartRestriction.DS.szt_lead_Jconj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:01:29.675372+00:00
-- url     : https://prove2.me/theorems/abc8a9fb-e54b-5d7d-97e8-6cebb3514355
-- title:
--   DS: szt lead Jconj
-- statement:
--   The DS construction uses the szt lead Jconj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigZeroTopA.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigZeroTopA.lean#L23-L42

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_93.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_DecALogLower
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_7a.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTopA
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

theorem ReciprocityTheory.ChartRestriction.DS.szt_lead_Jconj (ε : Fin n → Bool) (z : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    S7.lead i (Jm ε * z * Jm ε) = S7.lead i z := by sorry
