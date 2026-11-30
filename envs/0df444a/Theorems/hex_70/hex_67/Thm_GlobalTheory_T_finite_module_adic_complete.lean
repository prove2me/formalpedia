-- Prove2me | Theorems.hex_70.hex_67.Thm_GlobalTheory_T_finite_module_adic_complete
-- name    : GlobalTheory.T.finite_module_adic_complete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:45.111497+00:00
-- url     : https://prove2.me/theorems/70677300-474d-53e1-b3a7-42696023a7fe
-- title:
--   T: finite module adic complete
-- statement:
--   The T construction uses the finite module adic complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteModuleAdicCompleteStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteModuleAdicCompleteStatement.lean#L6-L7

import Mathlib
import Definitions.hex_78.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModuleAdicComplete
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_eb.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModuleAdicCompleteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_module_adic_complete : ∀ (O M : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [AddCommGroup M] [Module O M] [Module.Finite O M], IsAdicComplete (IsLocalRing.maximalIdeal O) M := by sorry
