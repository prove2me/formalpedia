-- Prove2me | Theorems.hex_80.hex_89.Thm_Formalism_ExponentWindows_noZeroSMulDivisors_quot
-- name    : Formalism.ExponentWindows.noZeroSMulDivisors_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:13.30187+00:00
-- url     : https://prove2.me/theorems/8089315d-437a-5353-b84d-5acb0260753e
-- title:
--   Exponent Windows: no Zero SMul Divisors quot
-- statement:
--   The Exponent Windows construction uses the no Zero SMul Divisors quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L301-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L301-L314

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}

theorem Formalism.ExponentWindows.noZeroSMulDivisors_quot (ϖ : O) (hϖ : Irreducible ϖ) (V : Submodule O (Fin r → O))
    (hV : Saturated ϖ V) : NoZeroSMulDivisors O ((Fin r → O) ⧸ V) := by sorry
