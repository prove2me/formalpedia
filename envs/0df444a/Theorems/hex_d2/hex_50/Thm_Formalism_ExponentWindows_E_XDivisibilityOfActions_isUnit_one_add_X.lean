-- Prove2me | Theorems.hex_d2.hex_50.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_isUnit_one_add_X
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.isUnit_one_add_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:20.937985+00:00
-- url     : https://prove2.me/theorems/d25059a1-feee-58e8-b853-ac1a9fa4e813
-- title:
--   XDivisibility Of Actions: is Unit one add X
-- statement:
--   The XDivisibility Of Actions construction uses the is Unit one add X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L83-L85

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.isUnit_one_add_X (a : PowerSeries O) : IsUnit (1 + X * a) := by sorry
