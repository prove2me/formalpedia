-- Prove2me | Theorems.hex_ae.hex_b9.Thm_WeilConjectures_CurveTrace_Twist_BoundaryRetraction_constant_globalSectionsGerm_injective
-- name    : WeilConjectures.CurveTrace.Twist.BoundaryRetraction.constant_globalSectionsGerm_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:34.685162+00:00
-- url     : https://prove2.me/theorems/aeb9b9f9-8270-58e0-929b-b7fa53e7fe37
-- title:
--   Global sections of a constant sheaf inject into a stalk on a connected scheme
-- statement:
--   Let $X$ be a preconnected scheme (universe $0$), $A$ an abelian group and $s$ a geometric point with separably closed field. The germ map from global sections of the constant sheaf $\underline A$ to its stalk at $s$ is injective.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm

open WeilConjectures WeilConjectures.CurveTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
variable {X : Scheme.{0}} (A : Ab.{1})

theorem WeilConjectures.CurveTrace.Twist.BoundaryRetraction.constant_globalSectionsGerm_injective [PreconnectedSpace X] {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Function.Injective (globalSectionsGerm s (const X A)) := by sorry
