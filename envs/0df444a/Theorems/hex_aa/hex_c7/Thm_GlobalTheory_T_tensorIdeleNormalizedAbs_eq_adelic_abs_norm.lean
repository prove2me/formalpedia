-- Prove2me | Theorems.hex_aa.hex_c7.Thm_GlobalTheory_T_tensorIdeleNormalizedAbs_eq_adelic_abs_norm
-- name    : GlobalTheory.T.tensorIdeleNormalizedAbs_eq_adelic_abs_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:35.557126+00:00
-- url     : https://prove2.me/theorems/aac7375a-89b6-5bfd-a5f2-cc272e0e4465
-- title:
--   T: tensor Idele Normalized Abs eq adelic abs norm
-- statement:
--   The T construction uses the tensor Idele Normalized Abs eq adelic abs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorIdeleNormalizedAbsEqAdelicAbsNormStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorIdeleNormalizedAbsEqAdelicAbsNormStatement.lean#L9-L10

import Mathlib
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleNormalizedAbsEqAdelicAbsNorm
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleNormalizedAbsEqAdelicAbsNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensorIdeleNormalizedAbs_eq_adelic_abs_norm : ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [Algebra F E] (y : (AF F ⊗[F] E)ˣ), (∏ w, ‖(fstA F (Algebra.norm (AF F) (y : AF F ⊗[F] E))) w‖) * ∏ᶠ v, ‖evalV F v (sndA F (Algebra.norm (AF F) (y : AF F ⊗[F] E)))‖ = (GlobalTheory.Doubling.absE F E y : ℝ) := by sorry
