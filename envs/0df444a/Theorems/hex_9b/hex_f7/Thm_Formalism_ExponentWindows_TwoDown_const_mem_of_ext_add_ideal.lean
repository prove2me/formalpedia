-- Prove2me | Theorems.hex_9b.hex_f7.Thm_Formalism_ExponentWindows_TwoDown_const_mem_of_ext_add_ideal
-- name    : Formalism.ExponentWindows.TwoDown.const_mem_of_ext_add_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:34:08.925632+00:00
-- url     : https://prove2.me/theorems/9bf78b5e-a3dd-433e-b52b-590fd4faa35c
-- title:
--   Two Down: const mem of ext add ideal
-- statement:
--   The Two Down construction uses the const mem of ext add ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L179-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L179-L199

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

theorem Formalism.ExponentWindows.TwoDown.const_mem_of_ext_add_ideal [IsPrincipalIdealRing O] (U : Submodule O (Fin r → O))
    (J : Ideal (PowerSeries O)) (e : O)
    (hQ : ∀ a c : O, (∃ g h, h ∈ J ∧ C c = C a * g + h) → ∃ x y, c = x * a + y * e)
    (δ : Fin r → O) (u : Fin r → PowerSeries O) (hu : u ∈ ext U) (jv : Fin r → PowerSeries O)
    (hjv : ∀ i, jv i ∈ J) (hδ : cst δ = u + jv) :
    ∃ u' ∈ U, ∃ w : Fin r → O, δ = u' + e • w := by sorry
