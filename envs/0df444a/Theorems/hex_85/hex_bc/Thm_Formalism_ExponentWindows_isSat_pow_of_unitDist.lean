-- Prove2me | Theorems.hex_85.hex_bc.Thm_Formalism_ExponentWindows_isSat_pow_of_unitDist
-- name    : Formalism.ExponentWindows.isSat_pow_of_unitDist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:33.479216+00:00
-- url     : https://prove2.me/theorems/85bcd1e4-06d7-425d-a2ae-1a60a5b9ddab
-- title:
--   Exponent Windows: is Sat pow of unit Dist
-- statement:
--   The Exponent Windows construction uses the is Sat pow of unit Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L153-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L153-L186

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.ExponentWindows.isSat_pow_of_unitDist (ϖ : O) (hϖ : Irreducible ϖ) (d : ℕ) (p : PowerSeries O)
    (hp : UnitDist ϖ d p) (k : ℕ) : IsSat ϖ (p ^ k) := by sorry
