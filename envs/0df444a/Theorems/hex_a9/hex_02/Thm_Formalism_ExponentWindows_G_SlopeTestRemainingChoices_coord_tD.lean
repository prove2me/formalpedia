-- Prove2me | Theorems.hex_a9.hex_02.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_coord_tD
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.coord_tD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:29:44.831738+00:00
-- url     : https://prove2.me/theorems/a902e464-240e-4fb4-8e9b-312c99a07357
-- title:
--   Slope Test Remaining Choices: coord t D
-- statement:
--   The Slope Test Remaining Choices construction uses the coord t D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L97-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L97-L106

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.coord_tD {ι : Type*} (b : Module.Basis ι LL D) (τ : Ks ≃ₐ[LL] Ks) (y : Ks ⊗[LL] D) (i : ι) :
    (Algebra.TensorProduct.basis Ks b).repr (tD D τ y) i =
      τ ((Algebra.TensorProduct.basis Ks b).repr y i) := by sorry
