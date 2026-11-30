-- Prove2me | Theorems.hex_a1.hex_a1.Thm_UpperTheory_bijective_sigma_spec_points_coproduct
-- name    : UpperTheory.bijective_sigma_spec_points_coproduct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:52.529933+00:00
-- url     : https://prove2.me/theorems/a1a19e4e-5188-4ec8-a404-197530973001
-- title:
--   Upper Theory: bijective sigma spec points coproduct
-- statement:
--   The Upper Theory construction uses the bijective sigma spec points coproduct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveSigmaSpecPointsCoproduct.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveSigmaSpecPointsCoproduct.lean#L5-L24

import Mathlib
import Definitions.hex_17.hex_4d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSigmaSpecPointsCoproduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits

theorem UpperTheory.bijective_sigma_spec_points_coproduct :
    ∀ {I : Type} (Z : I → Scheme.{0}) (K : Type) [Field K], Function.Bijective (fun p : (Σ c, (Spec (CommRingCat.of K) ⟶ Z c)) => p.2 ≫ Sigma.ι Z p.1) := by sorry
