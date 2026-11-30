-- Prove2me | Theorems.hex_a1.hex_bd.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd__X_06beb341b66d
-- name    : P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd__X_06beb341b66d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:34.44566+00:00
-- url     : https://prove2.me/theorems/a1bde7e8-ea83-577e-9168-7b6866ce5437
-- title:
--   P2 M Formalism Exponent Windows E XDivisibility Of Actions X dvd  X 06beb341b66d: P2 M Formalism Exponent Windows E XDivisibility Of Actions X dvd  X 06beb341b66d
-- statement:
--   The P2 M Formalism Exponent Windows E XDivisibility Of Actions X dvd  X 06beb341b66d construction uses the P2 M Formalism Exponent Windows E XDivisibility Of Actions X dvd  X 06beb341b66d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L32-L34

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

theorem P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd__X_06beb341b66d (B : Base O) (h : B.E3) : X ∣ B.φ X := by sorry

alias «Formalism».«ExponentWindows».«E».«XDivisibilityOfActions».«X_dvd_φX» := P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd__X_06beb341b66d
