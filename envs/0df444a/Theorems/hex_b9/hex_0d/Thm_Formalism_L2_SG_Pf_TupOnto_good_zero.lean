-- Prove2me | Theorems.hex_b9.hex_0d.Thm_Formalism_L2_SG_Pf_TupOnto_good_zero
-- name    : Formalism.L2.SG.Pf.TupOnto.good_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:53:21.397479+00:00
-- url     : https://prove2.me/theorems/b90d3b81-fd66-5c26-89bc-339e8684047a
-- title:
--   Tup Onto: good zero
-- statement:
--   The Tup Onto construction uses the good zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L31-L34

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
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
  (aa : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)

theorem Formalism.L2.SG.Pf.TupOnto.good_zero : Good aa 0 := by sorry
