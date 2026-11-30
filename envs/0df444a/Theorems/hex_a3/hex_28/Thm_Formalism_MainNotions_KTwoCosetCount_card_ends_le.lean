-- Prove2me | Theorems.hex_a3.hex_28.Thm_Formalism_MainNotions_KTwoCosetCount_card_ends_le
-- name    : Formalism.MainNotions.KTwoCosetCount.card_ends_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:39:29.740688+00:00
-- url     : https://prove2.me/theorems/a328e665-733b-5579-9d42-7383c2c20ec4
-- title:
--   KTwo Coset Count: card ends le
-- statement:
--   The KTwo Coset Count construction uses the card ends le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoCosetCount.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KTwoCosetCount.lean#L15-L19

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.KTwoCosetCount.card_ends_le (j : ℕ) (δ : ℕ → D.host.E) : (KappaEndpoints.k2ends D j δ).card ≤ j := by sorry
