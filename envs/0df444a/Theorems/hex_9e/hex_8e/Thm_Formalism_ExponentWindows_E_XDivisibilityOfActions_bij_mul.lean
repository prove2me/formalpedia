-- Prove2me | Theorems.hex_9e.hex_8e.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_bij_mul
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:43.100056+00:00
-- url     : https://prove2.me/theorems/9e8eb388-6adf-5ae2-aa8e-c6d643b686ca
-- title:
--   XDivisibility Of Actions: bij mul
-- statement:
--   The XDivisibility Of Actions construction uses the bij mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L300-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L300-L306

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_mul {a b : PowerSeries O} (ha : Function.Bijective fun v : V => a • v)
    (hb : Function.Bijective fun v : V => b • v) : Function.Bijective fun v : V => (a * b) • v := by sorry
