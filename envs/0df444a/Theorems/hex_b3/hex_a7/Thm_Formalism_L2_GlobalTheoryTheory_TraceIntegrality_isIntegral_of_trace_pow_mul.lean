-- Prove2me | Theorems.hex_b3.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isIntegral_of_trace_pow_mul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isIntegral_of_trace_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:09:37.123394+00:00
-- url     : https://prove2.me/theorems/b3a7fba2-5600-5d74-b158-ba4d093ed198
-- title:
--   Trace Integrality: is Integral of trace pow mul
-- statement:
--   The Trace Integrality construction uses the is Integral of trace pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L10-L50

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isIntegral_of_trace_pow_mul (E : Type) [Field E] [NumberField E] (x : E)
    (h : ∀ (n : ℕ) (b : 𝓞 E), Algebra.trace ℚ E (x ^ n * (b : E)) ∈ (algebraMap ℤ ℚ).range) :
    IsIntegral ℤ x := by sorry
