-- Prove2me | Theorems.hex_84.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_card_tuples
-- name    : Formalism.MainNotions.ColumnSystems.Pf.card_tuples
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:37.119213+00:00
-- url     : https://prove2.me/theorems/84363743-3dc4-5fe0-828f-429c02d66cac
-- title:
--   Pf: card tuples
-- statement:
--   The Pf construction uses the card tuples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ChainDim.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ChainDim.lean#L9-L15

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.card_tuples (r g : ℕ) (hr : 0 < r) : Nat.card {P : Fin r → ℕ // ∑ i, P i = g} = sdXi r g := by sorry
