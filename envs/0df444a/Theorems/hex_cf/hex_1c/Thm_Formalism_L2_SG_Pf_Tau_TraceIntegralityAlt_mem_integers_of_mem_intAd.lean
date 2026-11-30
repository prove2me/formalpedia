-- Prove2me | Theorems.hex_cf.hex_1c.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_mem_integers_of_mem_intAd
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.mem_integers_of_mem_intAd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:09.766694+00:00
-- url     : https://prove2.me/theorems/cf1c3f72-4e4b-5405-898f-cb43fd201d9b
-- title:
--   Trace Integrality Alt: mem integers of mem int Ad
-- statement:
--   The Trace Integrality Alt construction uses the mem integers of mem int Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L79-L85

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.mem_integers_of_mem_intAd {F : Type} [Field F] [NumberField F] (f : F)
    (h : algebraMap F (Formalism.MainNotions.S.Af F) f ∈ Formalism.UG.intAd F) : f ∈ (algebraMap (𝓞 F) F).range := by sorry
