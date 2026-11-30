-- Prove2me | Theorems.hex_9b.hex_c8.Thm_DualFramesAlt_Val_emult_pow_sub_one
-- name    : DualFramesAlt.Val.emult_pow_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:27.793796+00:00
-- url     : https://prove2.me/theorems/9bc84a8c-f8a2-4373-ba39-a10303d628e8
-- title:
--   Val: emult pow sub one
-- statement:
--   The Val construction uses the emult pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L52-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L52-L79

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

theorem DualFramesAlt.Val.emult_pow_sub_one (hodd : p ≠ 2) {u : ℤ_[p]} (hdvd : (p : ℤ_[p]) ∣ u - 1)
    (he : emultiplicity (p : ℤ_[p]) (u - 1) = 1) {k : ℕ} (hk : k ≠ 0) :
    emultiplicity (p : ℤ_[p]) (u ^ k - 1) = ((1 + padicValNat p k : ℕ) : ℕ∞) := by sorry
