-- Prove2me | Theorems.hex_58.hex_f1.Thm_Formalism_ExponentWindows_saturated_pow
-- name    : Formalism.ExponentWindows.saturated_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:32:39.819009+00:00
-- url     : https://prove2.me/theorems/58f188d3-3d5c-4260-978f-d54ddb1d4ce1
-- title:
--   Exponent Windows: saturated pow
-- statement:
--   The Exponent Windows construction uses the saturated pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L288-L293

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
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}

theorem Formalism.ExponentWindows.saturated_pow (ϖ : O) (V : Submodule O (Fin r → O)) (hV : Saturated ϖ V) (n : ℕ)
    (v : Fin r → O) (h : ϖ ^ n • v ∈ V) : v ∈ V := by sorry
