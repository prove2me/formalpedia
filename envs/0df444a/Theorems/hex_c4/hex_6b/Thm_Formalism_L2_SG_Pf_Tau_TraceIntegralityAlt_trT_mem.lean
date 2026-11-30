-- Prove2me | Theorems.hex_c4.hex_6b.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_trT_mem
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.trT_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:09.081825+00:00
-- url     : https://prove2.me/theorems/c46b819f-14e2-53c9-b204-858771889c1d
-- title:
--   Trace Integrality Alt: tr T mem
-- statement:
--   The Trace Integrality Alt construction uses the tr T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L147-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L147-L187

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.trT_mem (z : E ⊗[F] Formalism.MainNotions.S.Af F) (hz : z ∈ Formalism.MainNotions.S.IntAf F E) :
    trT F E z ∈ Formalism.UG.intAd F := by sorry
