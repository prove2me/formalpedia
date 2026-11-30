-- Prove2me | Theorems.hex_71.hex_10.Thm_GlobalTheory_T_groupAlgebraTrace_patternIdempotent_exchange
-- name    : GlobalTheory.T.groupAlgebraTrace_patternIdempotent_exchange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:25:10.770625+00:00
-- url     : https://prove2.me/theorems/7110a2e9-9767-4ef3-aa15-bd5c8037df9f
-- title:
--   T: group Algebra Trace pattern Idempotent exchange
-- statement:
--   The T construction uses the group Algebra Trace pattern Idempotent exchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTracePatternIdempotentExchangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTracePatternIdempotentExchangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fb.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTracePatternIdempotentExchange
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTracePatternIdempotentExchangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.groupAlgebraTrace_patternIdempotent_exchange : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (N k s : ℕ), N = k + 2 * s + 1 → ∀ χ : Gn g N → ℂ, IsClass χ → tr (eJ g N k s ψ) χ = tr (eJ' g N k ψ) χ := by sorry
