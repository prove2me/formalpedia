-- Prove2me | Theorems.hex_b8.hex_6d.Thm_Formalism_ExponentWindows_ne_zero_of_unitDist
-- name    : Formalism.ExponentWindows.ne_zero_of_unitDist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:58.861464+00:00
-- url     : https://prove2.me/theorems/b86d32f7-33b6-4b07-a6c2-99c6c54363b4
-- title:
--   Exponent Windows: ne zero of unit Dist
-- statement:
--   The Exponent Windows construction uses the ne zero of unit Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L437-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L437-L443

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

theorem Formalism.ExponentWindows.ne_zero_of_unitDist (ϖ : O) (hϖ : Irreducible ϖ) (d : ℕ) (p : PowerSeries O)
    (hp : UnitDist ϖ d p) : p ≠ 0 := by sorry
