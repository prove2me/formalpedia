-- Prove2me | Theorems.hex_49.hex_b3.Thm_Formalism_MainNotions_ColumnSystems_Pf_chains_finite
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chains_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:15.192229+00:00
-- url     : https://prove2.me/theorems/49b3795a-5641-5805-8c76-9f7673509f8f
-- title:
--   Pf: chains finite
-- statement:
--   The Pf construction uses the chains finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L128-L141

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Function
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.chains_finite (hCD : ChainDimAt) {s r : ℕ} (LLk : ChainLetters (2 * s + 1)) :
    {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ | IsChain LLk mu}.Finite := by sorry
