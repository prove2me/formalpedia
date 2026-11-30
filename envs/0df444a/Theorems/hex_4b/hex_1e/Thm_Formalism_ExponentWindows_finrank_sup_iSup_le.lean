-- Prove2me | Theorems.hex_4b.hex_1e.Thm_Formalism_ExponentWindows_finrank_sup_iSup_le
-- name    : Formalism.ExponentWindows.finrank_sup_iSup_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:41:50.594458+00:00
-- url     : https://prove2.me/theorems/4b1efe59-16cb-4e62-b476-9a22d0d287fb
-- title:
--   Exponent Windows: finrank sup i Sup le
-- statement:
--   The Exponent Windows construction uses the finrank sup i Sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L143-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L143-L163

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

theorem Formalism.ExponentWindows.finrank_sup_iSup_le (m : ℕ) (L : Submodule O (Fin r → O)) (F : ℕ → Submodule O (Fin r → O))
    (Dn : Finset ℕ) (hF : ∀ s ∈ Dn, finrank O (F s) ≤ m) :
    finrank O ↥(L ⊔ ⨆ s ∈ Dn, F s) ≤ finrank O L + m * Dn.card := by sorry
