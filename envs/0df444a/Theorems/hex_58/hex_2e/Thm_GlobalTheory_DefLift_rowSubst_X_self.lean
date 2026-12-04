-- Prove2me | Theorems.hex_58.hex_2e.Thm_GlobalTheory_DefLift_rowSubst_X_self
-- name    : GlobalTheory.DefLift.rowSubst_X_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:15:21.090155+00:00
-- url     : https://prove2.me/theorems/582e43a9-6990-5e95-b813-0dd4bd91aadf
-- title:
--   Def Lift: row Subst X self
-- statement:
--   The Def Lift construction uses the row Subst X self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L20-L22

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

theorem GlobalTheory.DefLift.rowSubst_X_self (τ : ι) (g : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (c : Fin n) :
    rowSubst n τ g (X (τ, j, c)) = ∑ i, g i j • X (τ, i, c) := by sorry
