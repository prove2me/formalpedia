-- Prove2me | Theorems.hex_69.hex_99.Thm_GlobalTheory_ThetaTransform_RealSchwartz_isRealLine_lineR
-- name    : GlobalTheory.ThetaTransform.RealSchwartz.isRealLine_lineR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:43:51.882612+00:00
-- url     : https://prove2.me/theorems/69990959-68e7-5be7-b238-ca8a80598ae7
-- title:
--   Real Schwartz: is Real Line line R
-- statement:
--   The Real Schwartz construction uses the is Real Line line R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInverseThetaTransformOnRealTranslates.lean#L148-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInverseThetaTransformOnRealTranslates.lean#L148-L155

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_67.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DerivativeClosedFunctionClassSmoothAndSchwartz
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInverseThetaTransformOnRealTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransform GlobalTheory.ThetaTransform.RealSchwartz
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThetaTransform.RealSchwartz.isRealLine_lineR {N : ℕ} (v : Fin N → mixedEmbedding.mixedSpace F) : IsRealLine (lineR v) := by sorry
