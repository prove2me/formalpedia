-- Prove2me | Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply
-- name    : Formalism.ExponentWindows.linExt_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:30:15.908431+00:00
-- url     : https://prove2.me/theorems/a05c97ac-f061-423b-b37e-932544150346
-- title:
--   Exponent Windows: lin Ext apply
-- statement:
--   The Exponent Windows construction uses the lin Ext apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L227-L228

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

theorem Formalism.ExponentWindows.linExt_apply (g : (Fin r → O) →ₗ[O] O) (u : Fin r → PowerSeries O) :
    linExt g u = ∑ i, u i * C (g (Pi.single i 1)) := by sorry
