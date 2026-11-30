-- Prove2me | Theorems.hex_7e.hex_62.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_exists_nat_mul_intAd
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_intAd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:03.497058+00:00
-- url     : https://prove2.me/theorems/7e623562-703b-4355-bd88-8c526d93ca67
-- title:
--   Trace Integrality Alt: exists nat mul int Ad
-- statement:
--   The Trace Integrality Alt construction uses the exists nat mul int Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L42-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L42-L77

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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_intAd {F : Type} [Field F] [NumberField F] (t : Formalism.MainNotions.S.Af F) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : Formalism.MainNotions.S.Af F) * t ∈ Formalism.UG.intAd F := by sorry
