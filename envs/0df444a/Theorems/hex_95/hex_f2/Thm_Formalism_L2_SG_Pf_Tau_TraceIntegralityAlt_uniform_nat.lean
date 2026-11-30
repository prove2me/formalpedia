-- Prove2me | Theorems.hex_95.hex_f2.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_uniform_nat
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.uniform_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:03.580851+00:00
-- url     : https://prove2.me/theorems/95f2504f-5ea2-5b66-a735-1e2b2c891a0d
-- title:
--   Trace Integrality Alt: uniform nat
-- statement:
--   The Trace Integrality Alt construction uses the uniform nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L230-L236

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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.uniform_nat {ι : Type} [Fintype ι] (P : ι → ℕ → Prop) (hP : ∀ i m k, P i m → P i (k * m))
    (h : ∀ i, ∃ m : ℕ, 1 ≤ m ∧ P i m) : ∃ m : ℕ, 1 ≤ m ∧ ∀ i, P i m := by sorry
