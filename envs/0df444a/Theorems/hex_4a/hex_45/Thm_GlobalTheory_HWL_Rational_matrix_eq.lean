-- Prove2me | Theorems.hex_4a.hex_45.Thm_GlobalTheory_HWL_Rational_matrix_eq
-- name    : GlobalTheory.HWL.Rational.matrix_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:12:20.864061+00:00
-- url     : https://prove2.me/theorems/4a45fc8e-3e6d-5dfb-a41a-df3ba93b3043
-- title:
--   Rational: matrix eq
-- statement:
--   The Rational construction uses the matrix eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicClosed.lean#L278-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicClosed.lean#L278-L294

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
variable {O : Type} [CommRing O] {n : ℕ}

theorem GlobalTheory.HWL.Rational.matrix_eq (j : E →+* R) (φ : R →+* R) {a b : ℕ} (A : Matrix (Fin a) (Fin a) E)
    (A' C : Matrix (Fin b) (Fin b) E) (Y : Matrix (Fin a) (Fin b) E) (U : Matrix (Fin a) (Fin b) R)
    (hC : A' * C = 1) (h : A.map j * U.map φ = U * A'.map j + Y.map j) {D : Type} [Fintype D]
    (σ : D ≃ Fin a × Fin b) (x : D) :
    ∑ y, j (A (σ x).1 (σ y).1 * C (σ y).2 (σ x).2) * φ (U (σ y).1 (σ y).2) - U (σ x).1 (σ x).2 =
      j ((Y * C) (σ x).1 (σ x).2) := by sorry
