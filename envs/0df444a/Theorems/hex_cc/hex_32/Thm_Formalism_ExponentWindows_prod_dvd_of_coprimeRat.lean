-- Prove2me | Theorems.hex_cc.hex_32.Thm_Formalism_ExponentWindows_prod_dvd_of_coprimeRat
-- name    : Formalism.ExponentWindows.prod_dvd_of_coprimeRat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:30.109342+00:00
-- url     : https://prove2.me/theorems/cc329e98-6345-4e43-aa26-596a3eaff545
-- title:
--   Exponent Windows: prod dvd of coprime Rat
-- statement:
--   The Exponent Windows construction uses the prod dvd of coprime Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L95-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L95-L116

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
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.ExponentWindows.prod_dvd_of_coprimeRat (ϖ : O) (S : Finset ℕ) (P : ℕ → PowerSeries O)
    (hs : ∀ s ∈ S, IsSat ϖ (P s)) (hc : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → CoprimeRat ϖ (P s) (P t))
    (Y : PowerSeries O) (hY : ∀ s ∈ S, P s ∣ Y) : (∏ s ∈ S, P s) ∣ Y := by sorry
