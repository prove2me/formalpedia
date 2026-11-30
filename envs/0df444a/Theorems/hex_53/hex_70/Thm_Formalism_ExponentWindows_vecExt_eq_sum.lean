-- Prove2me | Theorems.hex_53.hex_70.Thm_Formalism_ExponentWindows_vecExt_eq_sum
-- name    : Formalism.ExponentWindows.vecExt_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:32:37.855957+00:00
-- url     : https://prove2.me/theorems/5370e00e-3d2e-402f-958d-a701b18328c4
-- title:
--   Exponent Windows: vec Ext eq sum
-- statement:
--   The Exponent Windows construction uses the vec Ext eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L277-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L277-L280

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

theorem Formalism.ExponentWindows.vecExt_eq_sum (f : (Fin r → O) →ₗ[O] (Fin r → O)) (u : Fin r → PowerSeries O) :
    vecExt f u = ∑ i, u i • cst (f (Pi.single i 1)) := by sorry
