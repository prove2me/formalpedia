-- Prove2me | Theorems.hex_95.hex_38.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_one_tmul_mem
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.one_tmul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:30:10.450648+00:00
-- url     : https://prove2.me/theorems/9538df67-743a-4e26-ad43-9e297088bd7d
-- title:
--   Slope Test Remaining Choices: one tmul mem
-- statement:
--   The Slope Test Remaining Choices construction uses the one tmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L153-L156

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
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.one_tmul_mem [Nontrivial Ks] (X : Submodule LL D) (d : D)
    (h : (1 : Ks) ⊗ₜ[LL] d ∈ X.baseChange Ks) : d ∈ X := by sorry
