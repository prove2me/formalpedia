-- Prove2me | Theorems.hex_59.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_Gt_sum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Gt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:06:22.326342+00:00
-- url     : https://prove2.me/theorems/59f3b0d9-7b43-48dd-901d-d5193c1b6421
-- title:
--   Pf: Gt sum
-- statement:
--   The Pf construction uses the Gt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L167-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L167-L206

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

theorem Formalism.MainNotions.ColumnSystems.Pf.Gt_sum (hCD : ChainDimAt) (hNB : NumBranchAt) {s r : ℕ} (hr : 1 ≤ r) (LLk : ChainLetters (2 * s + 1)) (B : ℕ) :
    ∑ᶠ t, Gt (r := r) LLk B t = (∏ i, (sdXi (r + 1) (LLk.deg i) : ℚ)) * (sd r B : ℚ) := by sorry
