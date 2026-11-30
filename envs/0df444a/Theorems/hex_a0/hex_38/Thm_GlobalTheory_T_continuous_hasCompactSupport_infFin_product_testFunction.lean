-- Prove2me | Theorems.hex_a0.hex_38.Thm_GlobalTheory_T_continuous_hasCompactSupport_infFin_product_testFunction
-- name    : GlobalTheory.T.continuous_hasCompactSupport_infFin_product_testFunction
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:09:11.194439+00:00
-- url     : https://prove2.me/theorems/a038faea-4f5c-5366-8ed2-ef8743ce2950
-- title:
--   T: continuous has Compact Support inf Fin product test Function
-- statement:
--   The T construction uses the continuous has Compact Support inf Fin product test Function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousHasCompactSupportInfFinProductTestFuncStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousHasCompactSupportInfFinProductTestFuncStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousHasCompactSupportInfFinProductTestFunc
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_a3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousHasCompactSupportInfFinProductTestFuncStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_hasCompactSupport_infFin_product_testFunction : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (M n : ℕ) (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) (Φi : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ) (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ), Continuous Φi → HasCompactSupport Φi → Continuous Φf → HasCompactSupport Φf → IsProdInfFin Φ Φi Φf → Continuous Φ ∧ HasCompactSupport Φ := by sorry
