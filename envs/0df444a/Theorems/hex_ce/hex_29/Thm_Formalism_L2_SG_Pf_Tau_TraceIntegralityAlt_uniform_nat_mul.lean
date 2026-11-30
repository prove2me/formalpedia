-- Prove2me | Theorems.hex_ce.hex_29.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_uniform_nat_mul
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.uniform_nat_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:36.17377+00:00
-- url     : https://prove2.me/theorems/ce29d522-9680-527e-8c5a-704697ef3652
-- title:
--   Trace Integrality Alt: uniform nat mul
-- statement:
--   The Trace Integrality Alt construction uses the uniform nat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L87-L96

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

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.uniform_nat_mul {A : Type} [CommRing A] (R : Subring A) {ι : Type} [Fintype ι] (f : ι → A)
    (h : ∀ i, ∃ m : ℕ, 1 ≤ m ∧ (m : A) * f i ∈ R) : ∃ m : ℕ, 1 ≤ m ∧ ∀ i, (m : A) * f i ∈ R := by sorry
