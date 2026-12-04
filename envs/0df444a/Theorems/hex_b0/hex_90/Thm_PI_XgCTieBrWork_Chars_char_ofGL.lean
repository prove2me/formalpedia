-- Prove2me | Theorems.hex_b0.hex_90.Thm_PI_XgCTieBrWork_Chars_char_ofGL
-- name    : PI.XgCTieBrWork.Chars.char_ofGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:17:13.689623+00:00
-- url     : https://prove2.me/theorems/b090ad68-e444-5807-9900-134451df129c
-- title:
--   Chars: char of GL
-- statement:
--   The Chars construction uses the char of GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L28-L33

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

theorem PI.XgCTieBrWork.Chars.char_ofGL {k : Type} [Field k] {n : ℕ} (ρ : G →* GL (Fin n) k) (x : G) :
    (ofGL ρ).character x = Matrix.trace ((ρ x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by sorry
