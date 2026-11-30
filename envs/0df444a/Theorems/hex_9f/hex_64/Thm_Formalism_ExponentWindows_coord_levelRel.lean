-- Prove2me | Theorems.hex_9f.hex_64.Thm_Formalism_ExponentWindows_coord_levelRel
-- name    : Formalism.ExponentWindows.coord_levelRel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:33:29.658863+00:00
-- url     : https://prove2.me/theorems/9f64171c-6275-4e4c-9a35-53988c84912e
-- title:
--   Exponent Windows: coord level Rel
-- statement:
--   The Exponent Windows construction uses the coord level Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L445-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L445-L448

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

theorem Formalism.ExponentWindows.coord_levelRel (ϖ : O) (N k : ℕ) (y : Fin r → PowerSeries O) (L : PowerSeries O)
    (d : Fin r → O) (i : Fin r) :
    (C (ϖ ^ N) • (C (ϖ ^ k) • y - L • cst d)) i = C (ϖ ^ N) * (C (ϖ ^ k) * y i - L * C (d i)) := by sorry
