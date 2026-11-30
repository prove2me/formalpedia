-- Prove2me | Theorems.hex_9d.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tco_diagE
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.tco_diagE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:41:15.204368+00:00
-- url     : https://prove2.me/theorems/9d5d981f-e30d-503e-b218-73a07d785d80
-- title:
--   TRGap: tco diag E
-- statement:
--   The TRGap construction uses the tco diag E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ProdModeCharExp.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ProdModeCharExp.lean#L18-L30

import Definitions.hex_e0.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ActDiagMemOfWK
import Definitions.hex_c7.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeWt
import Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
import Definitions.hex_43.hex_58.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GeneratedSubStable
import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.tco_diagE (E : Fin n → Fin n → Module.End ℂ N) (a b : Fin n)
    (y : TensorProduct ℂ N (Fock n)) (s : Finset (Fin (n * n))) :
    tcoef ((fockBasis n).coord s) (diagE ε (eT E) cpT cmT a b y) =
      E a b (tcoef ((fockBasis n).coord s) y) +
        tcoef ((fockBasis n).coord s ∘ₗ sgE ε (cpFock (n := n)) cmFock a b) y := by sorry
