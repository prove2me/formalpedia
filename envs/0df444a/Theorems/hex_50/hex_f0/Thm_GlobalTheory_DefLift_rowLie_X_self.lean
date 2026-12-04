-- Prove2me | Theorems.hex_50.hex_f0.Thm_GlobalTheory_DefLift_rowLie_X_self
-- name    : GlobalTheory.DefLift.rowLie_X_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:49:50.772439+00:00
-- url     : https://prove2.me/theorems/50f0b8bb-2127-5030-bc0e-45b296e13c04
-- title:
--   Def Lift: row Lie X self
-- statement:
--   The Def Lift construction uses the row Lie X self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L42-L49

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RowActCoefPolyAndUnitaryDense
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.DefLift
open GlobalTheory GlobalTheory.DefLift
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.rowLie_X_self (τ : ι) (k l j : Fin m) (c : Fin n) :
    rowLie n τ k l (X (τ, j, c)) = if j = l then X (τ, k, c) else 0 := by sorry
