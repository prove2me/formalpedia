-- Prove2me | Theorems.hex_a7.hex_d1.Thm_GlobalTheory_exists_GL_conj_eq_diagonal_of_charpoly_eq_prod
-- name    : GlobalTheory.exists_GL_conj_eq_diagonal_of_charpoly_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:42:28.638663+00:00
-- url     : https://prove2.me/theorems/a7d16bea-2414-5b67-9dc9-0ca4ad72810c
-- title:
--   Global Theory: exists GL conj eq diagonal of charpoly eq prod
-- statement:
--   The Global Theory construction uses the exists GL conj eq diagonal of charpoly eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsGLConjEqDiagonalOfCharpolyEqProd.lean#L24-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsGLConjEqDiagonalOfCharpolyEqProd.lean#L24-L138

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_f6.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsGLConjEqDiagonalOfCharpolyEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory

theorem GlobalTheory.exists_GL_conj_eq_diagonal_of_charpoly_eq_prod :
    ∀ {C : Type} [CommRing C] [IsLocalRing C] (A : Matrix (Fin 3) (Fin 3) C) (p : Fin 3 → C),
      (∀ a b, a ≠ b → IsUnit (p a - p b)) → A.charpoly = ∏ a, (X - Polynomial.C (p a)) →
      ∃ h : GL (Fin 3) C, (h : Matrix (Fin 3) (Fin 3) C) * A *
        ((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) = Matrix.diagonal p := by sorry
