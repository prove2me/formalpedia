-- Prove2me | Theorems.hex_74.hex_c5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cast_sub_ge
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.cast_sub_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:22:06.34816+00:00
-- url     : https://prove2.me/theorems/74c556c0-45c3-5046-ad53-7934b1b1bf1d
-- title:
--   Symmetric Form Blocks: cast sub ge
-- statement:
--   The Symmetric Form Blocks construction uses the cast sub ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LowerBoundInitialMultiplicity.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LowerBoundInitialMultiplicity.lean#L16-L21

import Definitions.hex_5a.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_UTopVal
import Definitions.hex_a2.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LowerBoundInitialMultiplicity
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
variable (hS : SegFacts C0 CE1 CE2 X)
include hS

theorem Formalism.MainNotions.G.SymmetricFormBlocks.cast_sub_ge (w j : ℕ) : (w : ℝ) - j ≤ ((w - j : ℕ) : ℝ) := by sorry
