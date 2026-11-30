-- Prove2me | Theorems.hex_60.hex_f0.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_card_fib
-- name    : Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.card_fib
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:59.188634+00:00
-- url     : https://prove2.me/theorems/60f09386-329f-5685-a060-da6c112df0b6
-- title:
--   Quadratic Norm Bounds: card fib
-- statement:
--   The Quadratic Norm Bounds construction uses the card fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L12-L17

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
variable (K : Type) [Field K] [NumberField K]

theorem Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.card_fib (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) k).toFinset.card := by sorry
