-- Prove2me | Theorems.hex_8d.hex_9f.Thm_Formalism_ExponentWindows_finrank_sup_add_finrank_inf
-- name    : Formalism.ExponentWindows.finrank_sup_add_finrank_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:55:44.913033+00:00
-- url     : https://prove2.me/theorems/8d9f5172-485d-5fd5-bcd9-24c350312e3b
-- title:
--   Exponent Windows: finrank sup add finrank inf
-- statement:
--   The Exponent Windows construction uses the finrank sup add finrank inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L111-L115

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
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
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}

theorem Formalism.ExponentWindows.finrank_sup_add_finrank_inf (s t : Submodule O (Fin r → O)) :
    finrank O ↥(s ⊔ t) + finrank O ↥(s ⊓ t) = finrank O s + finrank O t := by sorry
