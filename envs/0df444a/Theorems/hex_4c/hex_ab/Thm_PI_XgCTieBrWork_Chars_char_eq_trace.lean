-- Prove2me | Theorems.hex_4c.hex_ab.Thm_PI_XgCTieBrWork_Chars_char_eq_trace
-- name    : PI.XgCTieBrWork.Chars.char_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:23.888587+00:00
-- url     : https://prove2.me/theorems/4cab6b69-1711-5879-9330-bf6c7c3f07e3
-- title:
--   Chars: char eq trace
-- statement:
--   The Chars construction uses the char eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L18-L21

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]

theorem PI.XgCTieBrWork.Chars.char_eq_trace {k : Type} [Field k] {n : ℕ} (ρ : Representation k G (Fin n → k)) (x : G) :
    ρ.character x = Matrix.trace (LinearMap.toMatrix' (ρ x)) := by sorry
