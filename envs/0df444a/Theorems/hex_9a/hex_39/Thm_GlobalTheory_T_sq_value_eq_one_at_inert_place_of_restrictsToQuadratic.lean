-- Prove2me | Theorems.hex_9a.hex_39.Thm_GlobalTheory_T_sq_value_eq_one_at_inert_place_of_restrictsToQuadratic
-- name    : GlobalTheory.T.sq_value_eq_one_at_inert_place_of_restrictsToQuadratic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:15:13.434691+00:00
-- url     : https://prove2.me/theorems/9a390de3-fbdc-5ac6-acc8-e525b5a145d2
-- title:
--   T: sq value eq one at inert place of restricts To Quadratic
-- statement:
--   The T construction uses the sq value eq one at inert place of restricts To Quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqValueEqOneAtInertPlaceOfRestrictsToQuadraticStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqValueEqOneAtInertPlaceOfRestrictsToQuadraticStatement.lean#L6-L7

import Mathlib
import Definitions.hex_32.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqValueEqOneAtInertPlaceOfRestrictsToQuadratic
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_d0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqValueEqOneAtInertPlaceOfRestrictsToQuadraticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sq_value_eq_one_at_inert_place_of_restrictsToQuadratic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (μ : (TensorProduct F (AF F) E)ˣ →* Circle) (b : ℕ), ResEta F E μ b → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)), IsInertAt F E v w → UnrAt μ w → val μ w ^ 2 = 1 := by sorry
