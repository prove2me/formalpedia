-- Prove2me | Theorems.hex_bb.hex_df.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__Lam_244c3523d0a6
-- name    : P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__Lam_244c3523d0a6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:36.593792+00:00
-- url     : https://prove2.me/theorems/bbdfef55-fb41-59ae-915c-41e98ce75b7c
-- title:
--   P2 M Formalism Exponent Windows E XDivisibility Of Actions  Lam 244c3523d0a6: P2 M Formalism Exponent Windows E XDivisibility Of Actions  Lam 244c3523d0a6
-- statement:
--   The P2 M Formalism Exponent Windows E XDivisibility Of Actions  Lam 244c3523d0a6 construction uses the P2 M Formalism Exponent Windows E XDivisibility Of Actions  Lam 244c3523d0a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L73-L81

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

theorem P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__Lam_244c3523d0a6 (B : Base O) (h3 : B.E3) (h4 : B.E4) (H : ℕ → ℕ) (ell : ℕ) :
    ∃ a : PowerSeries O, B.γ (Formalism.ExponentWindows.abelian₂ B.p H ell) = Formalism.ExponentWindows.abelian₂ B.p H ell * (1 + X * a) := by sorry

alias «Formalism».«ExponentWindows».«E».«XDivisibilityOfActions».«γLam» := P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__Lam_244c3523d0a6
