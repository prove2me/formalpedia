-- Prove2me | Theorems.hex_a9.hex_b7.Thm_Formalism_ExponentWindows_TwoDown_exists_adapted_basis
-- name    : Formalism.ExponentWindows.TwoDown.exists_adapted_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:14.809359+00:00
-- url     : https://prove2.me/theorems/a9b7e2d4-bdca-4fcf-860b-5b5ad67e86b1
-- title:
--   Two Down: exists adapted basis
-- statement:
--   The Two Down construction uses the exists adapted basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L88-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L88-L103

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}

theorem Formalism.ExponentWindows.TwoDown.exists_adapted_basis [IsPrincipalIdealRing O] (U : Submodule O (Fin r → O)) :
    ∃ b : Module.Basis (Fin r) O (Fin r → O), ∀ j, ∃ a : O,
      (∀ u ∈ U, b.repr u j ∈ Ideal.span {a}) ∧ a • b j ∈ U := by sorry
