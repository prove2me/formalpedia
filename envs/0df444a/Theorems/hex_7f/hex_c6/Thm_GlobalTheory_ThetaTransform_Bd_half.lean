-- Prove2me | Theorems.hex_7f.hex_c6.Thm_GlobalTheory_ThetaTransform_Bd_half
-- name    : GlobalTheory.ThetaTransform.Bd_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:39.635814+00:00
-- url     : https://prove2.me/theorems/7fc67eda-74ce-5c5c-87c5-dfa68630697b
-- title:
--   Theta Transform: Bd half
-- statement:
--   The Theta Transform construction uses the Bd half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulInvOf.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulInvOf.lean#L49-L50

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaTransform
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
variable [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ)
omit [Invertible (2 : AF F)]

theorem GlobalTheory.ThetaTransform.Bd_half (u u' : Fin N → AF F) : Bd (AF F) (half F N) u u' = u ⬝ᵥ u' := by sorry
