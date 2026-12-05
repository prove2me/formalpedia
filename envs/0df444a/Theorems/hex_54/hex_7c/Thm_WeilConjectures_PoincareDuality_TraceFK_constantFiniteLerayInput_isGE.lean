-- Prove2me | Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
-- name    : WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isGE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:02.175516+00:00
-- url     : https://prove2.me/theorems/547cc6ea-3fd8-51cb-b214-a3c7536a0982
-- title:
--   Constant finite Leray inputs are bounded below
-- statement:
--   For $i$ open, $r$ finite and $k$ open, $k_!Rr_*i_!\Lambda_\nu$ is concentrated in degrees $\ge0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_8b.hex_ab.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isLE
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekFiniteLerayTruncationZero WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isLE

theorem WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isGE (ℓ : ℕ) [Fact ℓ.Prime]
    {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] :
    ∀ ν : ℕ, ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r ⋙
      pullPlus (shriek k)).obj ν).IsGE 0 := by sorry
