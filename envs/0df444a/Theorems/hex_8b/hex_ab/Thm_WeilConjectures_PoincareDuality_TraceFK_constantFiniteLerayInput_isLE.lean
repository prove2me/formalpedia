-- Prove2me | Theorems.hex_8b.hex_ab.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isLE
-- name    : WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:35.525549+00:00
-- url     : https://prove2.me/theorems/8bab9255-d117-5833-961e-574a50e22338
-- title:
--   Constant finite Leray inputs are bounded above
-- statement:
--   For $i$ open, $r$ finite and $k$ open, $k_!Rr_*i_!\Lambda_\nu$ is concentrated in degrees $\le0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_0b.hex_71.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteShriek_isLE
import Mathlib
import Definitions.hex_76.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZero

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekFiniteLerayTruncationZero WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE

theorem WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isLE (ℓ : ℕ) [Fact ℓ.Prime]
    {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] :
    ∀ ν : ℕ, ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r ⋙
      pullPlus (shriek k)).obj ν).IsLE 0 := by sorry
