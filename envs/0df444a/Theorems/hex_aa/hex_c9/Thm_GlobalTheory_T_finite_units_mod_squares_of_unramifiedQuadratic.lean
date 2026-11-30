-- Prove2me | Theorems.hex_aa.hex_c9.Thm_GlobalTheory_T_finite_units_mod_squares_of_unramifiedQuadratic
-- name    : GlobalTheory.T.finite_units_mod_squares_of_unramifiedQuadratic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:50.928412+00:00
-- url     : https://prove2.me/theorems/aac94b29-34fd-5bc3-9c1c-760d29352587
-- title:
--   T: finite units mod squares of unramified Quadratic
-- statement:
--   The T construction uses the finite units mod squares of unramified Quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteUnitsModSquaresOfUnramifiedQuadraticStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteUnitsModSquaresOfUnramifiedQuadraticStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadratic
import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadraticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_units_mod_squares_of_unramifiedQuadratic : ∀ (K : UQ) (L : Type) [Field L] [Algebra K.E L] [FiniteDimensional K.E L], Finite (Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) := by sorry
