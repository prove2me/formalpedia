-- Prove2me | Theorems.hex_a2.hex_c7.Thm_GlobalTheory_T_bcris_regular_of_full_galois_line_units
-- name    : GlobalTheory.T.bcris_regular_of_full_galois_line_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:46:04.748154+00:00
-- url     : https://prove2.me/theorems/a2c73603-aee4-577f-bb38-19f3a2a535a6
-- title:
--   T: bcris regular of full galois line units
-- statement:
--   The T construction uses the bcris regular of full galois line units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisRegularOfFullGaloisLineUnitsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisRegularOfFullGaloisLineUnitsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfFullGaloisLineUnits
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_6b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfFullGaloisLineUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bcris_regular_of_full_galois_line_units : ∀ (l : ℕ) [Fact l.Prime] (C : Core l), (∀ b : Per.Bcris l, b ≠ 0 → (∀ g : GQ l, ∃ x : ℚ_[l], Per.σB g b = C.qB x * b) → IsUnit b) → C.Regular := by sorry
