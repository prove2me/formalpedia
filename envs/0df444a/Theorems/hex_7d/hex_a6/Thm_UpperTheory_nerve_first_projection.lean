-- Prove2me | Theorems.hex_7d.hex_a6.Thm_UpperTheory_nerve_first_projection
-- name    : UpperTheory.nerve_first_projection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:34:44.56914+00:00
-- url     : https://prove2.me/theorems/7da60f70-6c0f-5233-b3a8-eb22c3034c14
-- title:
--   Upper Theory: nerve first projection
-- statement:
--   The Upper Theory construction uses the nerve first projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NerveFirstProjection.lean#L79-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NerveFirstProjection.lean#L79-L90

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_ab.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveFirstProjection
import Theorems.hex_37.hex_4c.Thm_UpperTheory_Aff_fstV_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff

theorem UpperTheory.nerve_first_projection :
    ∀ (D : Type) [CommRing D] (d : ℕ) (n : SimplexCategoryᵒᵖ) (T : Scheme.{0}), Function.Bijective fun x : ((CN (L2 D d)).obj n).obj (op T) => (((CN.map (fstV D d) (fstV_rel D d)).app n).app (op T) x, (x.1 0).1.1.2 (Fin.last d)) := by sorry
