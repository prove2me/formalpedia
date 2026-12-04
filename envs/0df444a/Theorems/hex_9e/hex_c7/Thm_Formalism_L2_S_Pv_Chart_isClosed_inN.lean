-- Prove2me | Theorems.hex_9e.hex_c7.Thm_Formalism_L2_S_Pv_Chart_isClosed_inN
-- name    : Formalism.L2.S.Pv.Chart.isClosed_inN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:42:01.688392+00:00
-- url     : https://prove2.me/theorems/9ec77841-ba60-536e-87c2-d98f0992a4e3
-- title:
--   Chart: is Closed in N
-- statement:
--   The Chart construction uses the is Closed in N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ChartCG.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ChartCG.lean#L13-L21

import Definitions.hex_5d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartC
import Definitions.hex_5c.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartCG
import Theorems.hex_51.hex_fa.Thm_Formalism_L2_SG_Pf_Sinf_isClosed_inN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open MeasureTheory Finset NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Chart
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.Pv.Chart.isClosed_inN {n r : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) :
    IsClosed {g : Matrix (Fin n) (Fin n) ℂ | InN ε e z g} := by sorry
