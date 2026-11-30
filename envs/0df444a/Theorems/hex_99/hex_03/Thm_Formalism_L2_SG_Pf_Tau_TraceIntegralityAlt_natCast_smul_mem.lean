-- Prove2me | Theorems.hex_99.hex_03.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_natCast_smul_mem
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.natCast_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:07:51.667839+00:00
-- url     : https://prove2.me/theorems/99033257-08e8-5e42-b894-ff86a87c4efb
-- title:
--   Trace Integrality Alt: nat Cast smul mem
-- statement:
--   The Trace Integrality Alt construction uses the nat Cast smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L242-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L242-L244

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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.natCast_smul_mem (k : ℕ) {l : Fin I.n → I.E} (hl : l ∈ I.L) : (k : I.E) • l ∈ I.L := by sorry
