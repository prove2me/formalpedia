-- Prove2me | Theorems.hex_64.hex_91.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_Lf_upper
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:08.023049+00:00
-- url     : https://prove2.me/theorems/6491f61c-3529-5c95-8c79-42980862cbc6
-- title:
--   Trace Integrality Alt: Lf upper
-- statement:
--   The Trace Integrality Alt construction uses the Lf upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L250-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L250-L286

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
variable (I : Formalism.MainNotions.S.AutInst)

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_upper : ∃ d : ℕ, 1 ≤ d ∧ ∀ y ∈ I.Lf, ∀ i,
    (d : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) * y i ∈ Formalism.MainNotions.S.IntAf I.F I.E := by sorry
