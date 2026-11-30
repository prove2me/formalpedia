-- Prove2me | Theorems.hex_57.hex_3b.Thm_Formalism_ExponentWindows_E_Full_pow_mem_pair
-- name    : Formalism.ExponentWindows.E.Full.pow_mem_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:11:59.777428+00:00
-- url     : https://prove2.me/theorems/573bba22-e93b-5872-9797-42bf6c55a8ff
-- title:
--   Full: pow mem pair
-- statement:
--   The Full construction uses the pow mem pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFull.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFull.lean#L36-L50

import Mathlib
import Definitions.hex_e6.hex_76.Def_Formalism_DistinguishedUnitIdeals_WordConsts
import Definitions.hex_61.hex_b8.Def_Formalism_DistinguishedUnitIdeals_FinalE
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Full
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.ExponentWindows.E.Full.pow_mem_pair {ϖ : O} {p₁ p₀ : PowerSeries O} (h : CoprimeRat ϖ p₁ p₀) (b₁ b₀ : ℕ) :
    ∃ N : ℕ, C (ϖ ^ N) ∈ Ideal.span {p₁ ^ b₁, p₀ ^ b₀} := by sorry
