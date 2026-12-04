-- Prove2me | Theorems.hex_75.hex_49.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTM_closed
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restTM_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:28:00.386472+00:00
-- url     : https://prove2.me/theorems/7549599e-602a-5dae-b6bd-5a54aa98bb20
-- title:
--   Symmetric Form Blocks: rest TM closed
-- statement:
--   The Symmetric Form Blocks construction uses the rest TM closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/EpsilonBoundMConstant.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/EpsilonBoundMConstant.lean#L228-L236

import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExistsHigh
import Definitions.hex_2d.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_EpsilonBoundMConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restTM_closed : ∃ CM : ℝ, 1 ≤ CM ∧ ∀ (_D : Formalism.BasicNotions.D7) (C0 CE1 CE2 CYb Cde Ck CD Cb Cc : ℝ) (X : flipOneThree.Inst),
    2 ≤ CYb → 1 ≤ Cb → 0 ≤ CD → 1 ≤ C0 → 0 ≤ CE1 → 0 ≤ CE2 →
      flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → RestTM C0 CE1 CE2 X CM := by sorry
