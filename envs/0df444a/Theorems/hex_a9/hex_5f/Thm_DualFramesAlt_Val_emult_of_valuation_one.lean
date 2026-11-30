-- Prove2me | Theorems.hex_a9.hex_5f.Thm_DualFramesAlt_Val_emult_of_valuation_one
-- name    : DualFramesAlt.Val.emult_of_valuation_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:50.330018+00:00
-- url     : https://prove2.me/theorems/a95fe9b9-53cc-446e-b827-be209fdcd7c3
-- title:
--   Val: emult of valuation one
-- statement:
--   The Val construction uses the emult of valuation one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L31-L33

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]

theorem DualFramesAlt.Val.emult_of_valuation_one {x : ℤ_[p]} (hx : x ≠ 0) (h1 : x.valuation = 1) :
    emultiplicity (p : ℤ_[p]) x = 1 := by sorry
