-- Prove2me | Theorems.hex_65.hex_96.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_uTop_inj
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.uTop_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:30:21.677307+00:00
-- url     : https://prove2.me/theorems/6596ea88-83d4-46e9-9229-7722a601f374
-- title:
--   Symmetric Form Blocks: u Top inj
-- statement:
--   The Symmetric Form Blocks construction uses the u Top inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LettersExt.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LettersExt.lean#L16-L20

import Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
import Definitions.hex_e4.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LettersExt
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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.uTop_inj : Function.Injective (uTop (X.S C0 CE1 CE2)) := by sorry
