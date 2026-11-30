-- Prove2me | Theorems.hex_7d.hex_bf.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd_alg_sub
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.X_dvd_alg_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:35:16.377592+00:00
-- url     : https://prove2.me/theorems/7dbf1890-35ff-5ed0-b312-969487cf0114
-- title:
--   XDivisibility Of Actions: X dvd alg sub
-- statement:
--   The XDivisibility Of Actions construction uses the X dvd alg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L19-L30

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.X_dvd_alg_sub (f : PowerSeries O →ₐ[O] PowerSeries O) (hX : X ∣ f X) (a : PowerSeries O) :
    X ∣ f a - a := by sorry
