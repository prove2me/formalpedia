-- Prove2me | Theorems.hex_bc.hex_e5.Thm_GlobalTheory_placeAtInfE_mul
-- name    : GlobalTheory.placeAtInfE_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:37:13.643917+00:00
-- url     : https://prove2.me/theorems/bce53b71-1083-54fa-9c6a-791db7155e2d
-- title:
--   Global Theory: place At Inf E mul
-- statement:
--   The Global Theory construction uses the place At Inf E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormSolutionAdelicFromArchimedean.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormSolutionAdelicFromArchimedean.lean#L91-L103

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_58.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormSolutionAdelicFromArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
noncomputable section
open GlobalTheory
open Classical
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
variable {F w}
variable (F w) (E : Type) [Field E] [Algebra F E]

theorem GlobalTheory.placeAtInfE_mul (x y : w.Completion ⊗[F] E) :
    placeAtInfE F w E (x * y) = placeAtInfE F w E x * placeAtInfE F w E y := by sorry
