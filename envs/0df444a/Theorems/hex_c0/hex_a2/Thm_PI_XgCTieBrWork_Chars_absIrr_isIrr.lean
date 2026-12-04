-- Prove2me | Theorems.hex_c0.hex_a2.Thm_PI_XgCTieBrWork_Chars_absIrr_isIrr
-- name    : PI.XgCTieBrWork.Chars.absIrr_isIrr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:52:35.969579+00:00
-- url     : https://prove2.me/theorems/c0a2b7f1-cc53-5467-85a6-44c73f019034
-- title:
--   Chars: abs Irr is Irr
-- statement:
--   The Chars construction uses the abs Irr is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L119-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L119-L144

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

theorem PI.XgCTieBrWork.Chars.absIrr_isIrr [Fintype G] {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ) {χ : G → K}
    (hχ : Formalism.L2.DIV.IsAbsIrrChar χ) : Formalism.L2.NT.IsIrrChar (fun x => σ (χ x)) := by sorry
