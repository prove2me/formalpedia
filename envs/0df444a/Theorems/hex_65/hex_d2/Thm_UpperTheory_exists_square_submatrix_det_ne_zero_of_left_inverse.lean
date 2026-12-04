-- Prove2me | Theorems.hex_65.hex_d2.Thm_UpperTheory_exists_square_submatrix_det_ne_zero_of_left_inverse
-- name    : UpperTheory.exists_square_submatrix_det_ne_zero_of_left_inverse
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:40:19.89974+00:00
-- url     : https://prove2.me/theorems/65d2db3f-79e3-535c-a5ad-913972748891
-- title:
--   Upper Theory: exists square submatrix det ne zero of left inverse
-- statement:
--   The Upper Theory construction uses the exists square submatrix det ne zero of left inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsSquareSubmatrixDetNeZeroOfLeftInverse.lean#L5-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsSquareSubmatrixDetNeZeroOfLeftInverse.lean#L5-L33

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_e0.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsSquareSubmatrixDetNeZeroOfLeftInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology Polynomial

theorem UpperTheory.exists_square_submatrix_det_ne_zero_of_left_inverse :
    ∀ {B : Type} [CommRing B] [IsDomain B] {d r : ℕ} (X : Matrix (Fin d) (Fin r) B) (Z : Matrix (Fin r) (Fin d) B), Z * X = 1 → ∃ s : Fin r → Fin d, (X.submatrix s id).det ≠ 0 := by sorry
