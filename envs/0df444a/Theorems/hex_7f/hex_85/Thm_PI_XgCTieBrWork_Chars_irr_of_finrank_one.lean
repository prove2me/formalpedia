-- Prove2me | Theorems.hex_7f.hex_85.Thm_PI_XgCTieBrWork_Chars_irr_of_finrank_one
-- name    : PI.XgCTieBrWork.Chars.irr_of_finrank_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:17:14.167481+00:00
-- url     : https://prove2.me/theorems/7f8544db-9302-5c87-a0ff-1327cd6321f2
-- title:
--   Chars: irr of finrank one
-- statement:
--   The Chars construction uses the irr of finrank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L67-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean#L67-L117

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

theorem PI.XgCTieBrWork.Chars.irr_of_finrank_one {k : Type} [Field k] [Finite G] [NeZero (Nat.card G : k)] {V : Type} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (h : Module.finrank k (Representation.IntertwiningMap ρ ρ) = 1) :
    ρ.IsIrreducible := by sorry
