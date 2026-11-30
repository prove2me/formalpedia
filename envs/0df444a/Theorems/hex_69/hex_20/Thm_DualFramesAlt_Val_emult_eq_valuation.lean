-- Prove2me | Theorems.hex_69.hex_20.Thm_DualFramesAlt_Val_emult_eq_valuation
-- name    : DualFramesAlt.Val.emult_eq_valuation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:40.78573+00:00
-- url     : https://prove2.me/theorems/6920c799-662a-5af7-8fcf-ccba3becd75b
-- title:
--   Val: emult eq valuation
-- statement:
--   The Val construction uses the emult eq valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L16-L21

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

theorem DualFramesAlt.Val.emult_eq_valuation {x : ℤ_[p]} (hx : x ≠ 0) :
    emultiplicity (p : ℤ_[p]) x = x.valuation := by sorry
