-- Prove2me | Theorems.hex_c3.hex_19.Thm_GlobalTheory_DefLift_rowSubst_X_ne
-- name    : GlobalTheory.DefLift.rowSubst_X_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:15:16.925518+00:00
-- url     : https://prove2.me/theorems/c31913fb-e5c0-58f0-9d77-d1e0c748680a
-- title:
--   Def Lift: row Subst X ne
-- statement:
--   The Def Lift construction uses the row Subst X ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L24-L26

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

theorem GlobalTheory.DefLift.rowSubst_X_ne {τ ρ : ι} (h : ρ ≠ τ) (g : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (c : Fin n) :
    rowSubst n τ g (X (ρ, j, c)) = X (ρ, j, c) := by sorry
