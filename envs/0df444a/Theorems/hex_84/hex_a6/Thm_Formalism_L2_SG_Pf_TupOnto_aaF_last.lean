-- Prove2me | Theorems.hex_84.hex_a6.Thm_Formalism_L2_SG_Pf_TupOnto_aaF_last
-- name    : Formalism.L2.SG.Pf.TupOnto.aaF_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:52:21.189226+00:00
-- url     : https://prove2.me/theorems/84a698f4-1f44-55fb-ba5b-5adcb1505ebf
-- title:
--   Tup Onto: aa F last
-- statement:
--   The Tup Onto construction uses the aa F last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L501-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L501-L502

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Saturated

theorem Formalism.L2.SG.Pf.TupOnto.aaF_last (D : D7) : Formalism.L2.SG.Pf.FibQ.aaF D (Fin.last D.R.rS) = 1 := by sorry
