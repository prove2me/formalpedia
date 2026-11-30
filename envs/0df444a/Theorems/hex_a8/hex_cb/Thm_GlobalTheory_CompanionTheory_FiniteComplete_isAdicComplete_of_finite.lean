-- Prove2me | Theorems.hex_a8.hex_cb.Thm_GlobalTheory_CompanionTheory_FiniteComplete_isAdicComplete_of_finite
-- name    : GlobalTheory.CompanionTheory.FiniteComplete.isAdicComplete_of_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:58.117282+00:00
-- url     : https://prove2.me/theorems/a8cbf2a0-c572-4435-a0ea-0406268333e9
-- title:
--   Finite Complete: is Adic Complete of finite
-- statement:
--   The Finite Complete construction uses the is Adic Complete of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteModuleAdicComplete.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteModuleAdicComplete.lean#L7-L26

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_78.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModuleAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FiniteComplete

theorem GlobalTheory.CompanionTheory.FiniteComplete.isAdicComplete_of_finite : ∀ (O M : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [AddCommGroup M] [Module O M]
    [Module.Finite O M], IsAdicComplete (IsLocalRing.maximalIdeal O) M := by sorry
