-- Prove2me | Theorems.hex_b4.hex_d3.Thm_PI_XgCTieBrWork_Chars_star_trace_inv
-- name    : PI.XgCTieBrWork.Chars.star_trace_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:16:36.805781+00:00
-- url     : https://prove2.me/theorems/b4d3319e-72e1-5f1b-aaf7-489bc8d6f688
-- title:
--   Chars: star trace inv
-- statement:
--   The Chars construction uses the star trace inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L39-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L39-L65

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

theorem PI.XgCTieBrWork.Chars.star_trace_inv [Fintype G] {n : ℕ} (ρ : G →* GL (Fin n) ℂ) (g : G) :
    star (Matrix.trace ((ρ g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) =
      Matrix.trace ((ρ g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by sorry
