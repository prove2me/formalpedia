-- Prove2me | Theorems.hex_62.hex_62.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_mem
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:44.983981+00:00
-- url     : https://prove2.me/theorems/626274ba-1efc-5f87-a3f3-845974dbf2ac
-- title:
--   Slope Test Remaining Choices: aeval mem
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L216-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L216-L233

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_mem (T : Module.End LL W) (p : Submodule LL W) (hp : ∀ v ∈ p, T v ∈ p)
    (P : Polynomial LL) {v : W} (hv : v ∈ p) : Polynomial.aeval T P v ∈ p := by sorry
