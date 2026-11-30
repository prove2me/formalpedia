-- Prove2me | Theorems.hex_b8.hex_7f.Thm_GlobalTheory_AdelicU_heightGL_eq_one_iff
-- name    : GlobalTheory.AdelicU.heightGL_eq_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:35:36.25768+00:00
-- url     : https://prove2.me/theorems/b87fb9b5-1e32-5263-9885-b8c368f64292
-- title:
--   Adelic U: height GL eq one iff
-- statement:
--   The Adelic U construction uses the height GL eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L414-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L414-L428

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.AdelicU.heightGL_eq_one_iff {g : GL n (AF F ⊗[F] E)} : heightGL F g = 1 ↔
    (∀ w, htInf F w (bc (compInf F E w) g) = 1) ∧ ∀ v, htFin F v (bc (compFin F E v) g) = 1 := by sorry
