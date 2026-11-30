-- Prove2me | Theorems.hex_59.hex_81.Thm_GlobalTheory_T_adic_complete_algebra_lifting_unique
-- name    : GlobalTheory.T.adic_complete_algebra_lifting_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:35.955202+00:00
-- url     : https://prove2.me/theorems/598192dd-236e-569f-8c76-6501a1b0248c
-- title:
--   T: adic complete algebra lifting unique
-- statement:
--   The T construction uses the adic complete algebra lifting unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AdicCompleteAlgebraLiftingUniqueStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AdicCompleteAlgebraLiftingUniqueStatement.lean#L5-L6

import Mathlib
import Definitions.hex_99.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AdicCompleteAlgebraLiftingUnique
import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AdicCompleteAlgebraLiftingUniqueStatement
import Theorems.hex_21.hex_cf.Thm_GlobalTheory_CompanionTheory_Relay_adic_complete_algebra_lifting_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adic_complete_algebra_lifting_unique : ∀ (R A B : Type) [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Module.Finite R A] (I : Ideal R) [IsAdicComplete I R] (f : ∀ e : ℕ, B →ₐ[R] A ⧸ (I ^ (e + 1)).map (algebraMap R A)), (∀ e (b : B) (a : A), Ideal.Quotient.mk _ a = f (e + 1) b → Ideal.Quotient.mk _ a = f e b) → ∃! g : B →ₐ[R] A, ∀ e b, Ideal.Quotient.mk _ (g b) = f e b := by sorry
